// Modified for Psychies No Return Co-op by Psych since 2 December 2026. GPL-3.0; terms: NOTICE and, for Psych's changes, NOTICE-PSYCHIES.
#include "coop/enemysync.hpp"
#include "coop/pidtrack.hpp"
#include "net/game/worker-actor.hpp"
#include "coop/enemyweapon.hpp"
#include "coop/wavecopy.hpp"
#include "coop/combat-pose-logic.hpp"
#include "coop/vox-queue.hpp"
#include "coop/hurtguard.hpp"
#include "coop/aggro-logic.hpp"
#include "coop/nrlook.hpp"              // partner companion Look2 async preload
#include "coop/lootsync.hpp"            // SHARED LOOT: our kill's drop roll goes out before the kill
#include "coop/lobbylink.hpp"           // SharedLoot
#include "coop/victim-hold-logic.hpp"

#include "engine/script.hpp"
#include "net-protocol.hpp"
#include "net-session.hpp"
#include "net-player.hpp"
#include "net-engine.hpp"
#include "log.hpp"
#include "engine/structs.hpp"
#include "coop/coop.hpp"
#include "coop/downed.hpp"
#include "coop/downed-anims.hpp"
#include "net-hooks.hpp"
#include "anim.hpp"
#include <bit>
#include "net-common.hpp"   // g_base
#include "sid/sidbase.hpp"
#include "safe-mem.hpp"

#include <array>
#include <atomic>
#include <cmath>
#include <cstring>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <mutex>
#include <algorithm>

namespace coop::enemies {

    namespace {

        // ------------------------------------------------------------------ shared helpers
        // enemies whose streamed pose never fit our copy's rig; their packets are ignored this encounter
        // (defined up here -- learning a new rig variant clears it)
        std::unordered_set<StringId64> g_crRigMismatch;
        uint32_t g_rigLearnGen = 0;                        // 1 whenever NetLearnEnemyRig adds a rig (see TickRxCombat)

        float EnemyHealth(StringId64 npc)
        {
            return coop::hurtguard::EnemyHealthSample(DC::Call<"get-object-health">(npc));
        }
        bool IsDead(StringId64 npc) { return coop::hurtguard::ConfirmEnemyDeath(DC::Call<"character-is-dead?">(npc)); }
        bool IsDeadOrZeroHp(StringId64 npc) { return IsDead(npc) || EnemyHealth(npc) <= 0.0f; }

        StringId64 g_remoteBuddyCopySid = 0;               // our spawned visual puppet of the partner's AI companion

        // The partner puppet borrows an NPC spawner, so its name can match a real enemy on the
        // other machine. It is never synced in either direction.
        bool IsPuppetImpl(StringId64 npc)
        {
            if (npc && npc == g_remoteBuddyCopySid) return true;
            if (npc == SID("player")) return true;             // our own player is no enemy: an enemy message must never hit, move or burn it
            for (NetPlayer& p : NetPlayers::Remotes())
                if (p.npcSid == npc) return true;
            return false;
        }

        // ------------------------------------------------------------------ damage / deaths
        // What this machine last knew about each enemy, so only real changes are sent and a
        // change received from the partner is not echoed back as our own.
        struct Known {
            float health = -1.0f;
            bool  dead = false;
            coop::hurtguard::EnemyDamageTotals damage{};
            coop::hurtguard::SmallHitBurst smallHits{};
            float seenAt = -100.0f;                        // g_clock when TickDamage first listed it here
            float maxHealth = 0.0f;                        // Rat King and his stalker only (ScriptTookHealth)
        };
        std::unordered_map<StringId64, Known> g_known;
        float g_dmgAccum = 0.0f;
        constexpr float kDamageInterval = 1.0f / 60.0f;    // 60 Hz: a hit / kill reaches the other PC at most ~17 ms after it lands here

        // Encounter load barrier. 0 until the first armed encounter. Packets from
        // another epoch are the previous round and are not applied.
        uint32_t g_encEpoch = 0;
        std::atomic<uint32_t> g_publishedEpoch{0}; // worker hooks read only this mirror
        coop::wavecopy::PoseOrder g_victimOrder{};
        std::unordered_map<StringId64, coop::wavecopy::PoseOrder> g_combatOrder;

        // True when the leading u32 matches. Advances data/size past it.
        bool EpochOk(const uint8_t*& data, size_t& size, const char* handler)
        {
            if (size < sizeof(uint32_t)) return false;
            uint32_t ep = 0;
            std::memcpy(&ep, data, sizeof(ep));
            if (ep != g_encEpoch) {
                // an epoch desync must never break enemy sync silently. At most one line
                // every 2 s, 20 per session.
                static uint64_t s_lastMs = 0;
                static int s_lines = 0;
                const uint64_t nowMs = GetTickCount64();
                if (s_lines < 20 && (s_lines == 0 || nowMs - s_lastMs >= 2000)) {
                    s_lastMs = nowMs;
                    ++s_lines;
                    TO1_LOG("[enemies] a packet of encounter %u was ignored, we are in %u (%s; normal while one PC still loads)\n", ep, g_encEpoch, handler);
                }
                return false;
            }
            data += sizeof(uint32_t);
            size -= sizeof(uint32_t);
            return true;
        }

        void FlushDamage(std::vector<CoopEnemyEntry>& out)
        {
            if (!g_encEpoch && coop::InNoReturn()) return; // no damage packet shared by two loading gaps
            static_assert(sizeof(uint32_t) + kCoopEnemyPerEvent * sizeof(CoopEnemyEntry) <= 200,
                "enemy event with epoch fits the event cap");
            size_t i = 0;
            while (i < out.size()) {
                const size_t n = (std::min)(out.size() - i, static_cast<size_t>(kCoopEnemyPerEvent));
                uint8_t buf[sizeof(uint32_t) + kCoopEnemyPerEvent * sizeof(CoopEnemyEntry)];
                std::memcpy(buf, &g_encEpoch, sizeof(uint32_t));
                std::memcpy(buf + sizeof(uint32_t), &out[i], n * sizeof(CoopEnemyEntry));
                net::session::SendEventRaw(NEVT_COOP_ENEMY, buf,
                    static_cast<uint8_t>(sizeof(uint32_t) + n * sizeof(CoopEnemyEntry)));
                i += n;
            }
            out.clear();
        }

        // A death from the partner: kill our copy through the engine's own damage path (the
        // same call Twelve Weeks uses for its death blow), so it ragdolls and counts as dead
        // for the level scripts. Falls back to zero health if the attack is refused.
        void StopRxEnemyAnim();
        void DropCombatPoseCaches(StringId64 npc, bool fade = false);   // combat pose streaming (below)
        uint32_t EnemyProcessId(uintptr_t proc);     // an object's ProcessId, constant when heap compaction moves it (below)
        bool IsScriptModeFollower(StringId64 npc);   // followers (below)
        bool IsRagdolling(StringId64 npc);           // defined below
        bool StartDeathStream(StringId64 npc, const char* why);   // defined below
        void MuteDeathGrenade(StringId64 npc);       // defined below
        bool OwnedHere(StringId64 npc);              // defined below (status effects)
        void StatusRoleChanged(StringId64 npc);      // r78a: defined below (status hand-off)
        bool IsOfClass(uintptr_t obj, uintptr_t classIdRva);   // defined below (leashes)
        void RememberHarmlessCopy(uintptr_t obj, uint32_t ms = 20000);   // defined below (enemy throws)
        constexpr uintptr_t kRvaInfectedClassId = 0x3DB1B18;   // Infected_Cast exe+59D2B0 class id
        StringId64 g_rxAnimNpc = 0;
        StringId64 g_rvNpc = 0;          // partner side: the enemy posed by the partner's execution stream (below)
        StringId64 g_rvDying = 0;        // killed copy still holding the partner's last streamed pose
        uint64_t   g_rvDyingMs = 0;      // GetTickCount64() of that kill
        StringId64 g_localGrabNpc = 0;   // local player's currently grabbed enemy (follower & combat-pose yielded)
        float g_weIgnoredTill = -1.0f, g_copyIgnoredTill = -1.0f;   // g_clock: NPCs ignore our downed player / the partner's copy till then (TickDownedIgnore)
        bool g_meleeOnTheirs = false;    // host: our player fights an enemy the partner's PC runs (TickAggroSplit takes it back at once)
        std::unordered_map<StringId64, float> g_rvDeadAt;   // enemies the partner is executing / killing -> g_clock of their last death-pose packet

        // No Return Rat King cinematics (TickBossIgc). Each PC runs its own copy of the split and death
        // cinematic state scripts; both start only from the engine damage event 17635CC65F7FDD2E, which a synced
        // health change or a remote kill never raises on the PC that did not land the hit.
        struct BossIgc {
            StringId64 proc;          // level process running the cinematic's state script
            StringId64 wait[2];       // states waiting for the trigger hit (forcing allowed)
            StringId64 start;         // where the trigger hit sends it: spot search, then the animation
            StringId64 play[2];       // animation states: told to the partner; our own cinematic poses its NPCs
            StringId64 npcs[3];       // the NPCs its animate_ calls drive
        };
        constexpr StringId64 kBossRk     = 0x4338A33FA90A7E57ull;   // npc-ratking-bloater-1
        constexpr StringId64 kBossSs2    = 0x4949A4548964917Dull;   // npc-superstalker-2 (split-off stalker)
        constexpr StringId64 kBossSs3    = 0x4949A35489648FCAull;   // npc-superstalker-3 (rider, kill-entity'd by the split)
        constexpr StringId64 kStWaitHit  = 0xC36C899CECD188E2ull;   // both scripts: waits for 17635CC65F7FDD2E
        constexpr StringId64 kStComplete = 0x3112EC9AA29AB642ull;   // 'complete
        constexpr BossIgc kBossIgc[] = {
            { 0x109AAD533305715Eull,                                 // ss-med-ratking-igc-split-1
              { 0x0FC8A9D57666ACE0ull, kStWaitHit }, 0xFFCE2EB0898E3FD6ull,
              { 0x8C2F97485A481152ull, 0x18BB58BD3BDB42DBull }, { kBossRk, kBossSs2, kBossSs3 } },
            { 0x32D172576C7CE56Dull,                                 // ss-t2r-med-ratking-igc-death-1
              { kStWaitHit, kStWaitHit }, 0xAB30D61AB1A1F580ull,
              { 0xAA0ED2AFF3375A78ull, 0xE5A232A19FAB4279ull }, { kBossRk, kBossRk, kBossRk } },
        };
        constexpr int kBossIgcN = static_cast<int>(sizeof(kBossIgc) / sizeof(kBossIgc[0]));
        constexpr int kIgcDeath = 1;
        struct BossIgcRt { StringId64 state = 0; float forceUntil = -1.0f; float nextForce = 0.0f; };
        BossIgcRt  g_bossIgc[kBossIgcN];
        StringId64 g_bossDeathNpc = 0;   // a partner's boss kill that our own death cinematic carries out (never echoed back)
        float      g_bossDeathAt = 0.0f;
        bool DeferBossDeath(StringId64 npc);   // (below)
        void EndGrabStreamOn(StringId64 npc);  // (below)
        void ForceBossIgc(int i, const char* why);   // (below)

        bool InPair(StringId64 s, const StringId64 (&set)[2]) { return s != 0 && (s == set[0] || s == set[1]); }

        // A local boss cinematic animates this NPC right now: no stream, locator / move write, guard, authority swap or
        // replayed hit may touch it (any of them overwrote animate_ in the run).
        bool BossIgcHolds(StringId64 npc)
        {
            if (!npc) return false;
            for (int i = 0; i < kBossIgcN; ++i) {
                if (!InPair(g_bossIgc[i].state, kBossIgc[i].play)) continue;
                for (StringId64 n : kBossIgc[i].npcs) if (n == npc) return true;
            }
            return false;
        }

        // After the split the Rat King's script takes 0.75 of every hit on him off the stalker as well (event 17635CC65F7FDD2E, only
        // while the stalker has over 300 and both together over 600) and lowers its maximum with it. A replayed hit raised that event
        // too, and the partner's share came as damage besides: the stalker lost it twice. coop.cpp drops the replay's event.
        std::atomic<uint32_t> g_rkReplayTid{ 0 };
        StringId64 BossIgcState(const BossIgc& b);   // (below)
        struct RatKingReplay {
            explicit RatKingReplay(StringId64 npc)
            {
                if (npc != kBossRk || !ENTITY::DOES_EXIST(kBossSs2) || IsDead(kBossSs2)) return;
                if (const StringId64 s = BossIgcState(kBossIgc[0]); s && s != kStComplete) return;   // the split script kills this process just before it starts to share
                const float stalker = EnemyHealth(kBossSs2);
                if (stalker > 300.0f && stalker + EnemyHealth(kBossRk) > 600.0f) g_rkReplayTid.store(GetCurrentThreadId());
            }
            ~RatKingReplay() { g_rkReplayTid.store(0); }
        };
        // health went down and the maximum with it: that script did it, no hit
        bool ScriptTookHealth(StringId64 npc, Known& k)
        {
            if (npc != kBossSs2 && npc != kBossRk) return false;
            const float max = floatFromUint64(DC::Call<"get-object-max-health">(npc));
            if (!(max > 0.0f)) return false;
            return max < std::exchange(k.maxHealth, max) - 0.5f;
        }

        std::unordered_set<StringId64> g_meleeDisabledNpcs;   // enemies with npc-disable-melee while partner/buddy holds them

        void SetEnemyMeleeBlocked(StringId64 npc, bool blocked)
        {
            if (!npc) return;
            if (blocked) {
                if (g_meleeDisabledNpcs.insert(npc).second && ENTITY::DOES_EXIST(npc) && !IsDead(npc))
                    DC::Call<"npc-disable-melee">(npc);
            } else {
                if (g_meleeDisabledNpcs.erase(npc) > 0 && ENTITY::DOES_EXIST(npc) && !IsDead(npc))
                    DC::Call<"npc-enable-melee">(npc);
            }
        }

        // off: the enemy has been told to let go, at = when. Before that the partner steps in for the game's own rescue `save`, which starts at `at`.
        // him: the partner's copy, while it and the enemy are in that rescue's move together.
        struct Pulled { StringId64 npc = 0; float at = 0.0f; const downed::anim::Save* save = nullptr; StringId64 him = 0; bool off = false, seen = false, hard = false, stunned = false, told = false; };
        Pulled g_pulled;                                      // the enemy the partner has pulled off us
        void EndPulled()
        {
            const Pulled p = std::exchange(g_pulled, {});
            const bool lives = p.off && ENTITY::DOES_EXIST(p.npc) && !IsDead(p.npc);
            if (p.him && ENTITY::DOES_EXIST(p.him) && !IsDead(p.him)) {        // both: at its end the copy alone would still start another attack
                if (lives && DC::Call<"characters-in-melee?">(p.npc, p.him, 0ull) == 1) DC::Call<"npc-abort-melee-action">(p.npc);
                DC::Call<"npc-abort-melee-action">(p.him);
            }
            if (lives && !g_meleeDisabledNpcs.count(p.npc)) DC::Call<"npc-enable-melee">(p.npc);
        }

        void ClearAllMeleeBlocks()
        {
            for (StringId64 npc : g_meleeDisabledNpcs)
                if (npc && ENTITY::DOES_EXIST(npc) && !IsDead(npc)) DC::Call<"npc-enable-melee">(npc);
            g_meleeDisabledNpcs.clear();
        }

        // the engine's own ending for an NPC that dies with no death animation (NpcHitCtrl_PlayDeathReaction,
        // exe+5FE06A..5FE0A9): npc[+0x9FD] |= 1; Character_StartRagdoll exe+1CEB020(npc, dead 1, default settings 0,
        // 0.2 s blend, 0); Character_RagdollGoLimp exe+1CE5B80(npc, -1.0f, reason). The body falls from the pose it holds.
        bool StartDeathRagdollAt(uintptr_t obj)
        {
            using StartRagdollFn = uint8_t(__fastcall*)(uintptr_t, uint8_t, uint64_t, float, uint8_t);
            using GoLimpFn = void(__fastcall*)(uintptr_t, float, const char*, uint8_t);
            if (!San(obj)) return false;
            const uint8_t flags = Rd<uint8_t>(obj + 0x9FD);
            if (!Wr<uint8_t>(obj + 0x9FD, static_cast<uint8_t>(flags | 1u))) return false;
            const StartRagdollFn start = GameFn<StartRagdollFn>(0x1CEB020);
            const GoLimpFn limp = GameFn<GoLimpFn>(0x1CE5B80);
            bool ok = false;
            __try {                                                 // CALLs into the engine only
                ok = start(obj, 1, 0, 0.2f, 0) != 0;
                if (ok) limp(obj, -1.0f, "pnr: partner's death pose", 1);
            }
            __except (EXCEPTION_EXECUTE_HANDLER) {}
            if (!ok) Wr<uint8_t>(obj + 0x9FD, flags);
            return ok;
        }

        void ApplyDeath(StringId64 npc, uintptr_t from = 0)   // from = the killer's puppet (0: our player)
        {
            MuteDeathGrenade(npc);                         // before npc-die, whose 'npc-died runs the death-bomb modifier
            // if our local player is mid-melee / mid-grab on this enemy right as the partner's
            // kill lands, abort the local paired melee FIRST so camera/look controls never lock up.
            // In the game's own rescue our player is no part of its move: he plays on, and TickPulled ends the rest.
            if (g_pulled.him && npc == g_pulled.npc) DC::Call<"npc-abort-melee-action">(npc);
            else if (coop::ShouldAbortLocalMeleeOnEnemyDeath(
                    DC::Call<"npc-in-melee-with-player?">(npc) == 1,
                    g_localGrabNpc == npc,
                    MELEE::GET_CURRENT_MELEE_ACTION(SID("player")) != 0)) {
                net::engine::StopMeleeAction(SID("player"));
                DC::Call<"npc-abort-melee-action">(npc);
                TO1_LOG("[grab] our melee on %016llX was stopped: the partner killed it\n", static_cast<unsigned long long>(npc));
            }
            if (g_localGrabNpc == npc) g_localGrabNpc = 0;
            EndGrabStreamOn(npc);                          // our grab stream on it ends with the partner's kill
            g_meleeDisabledNpcs.erase(npc);
            // never guard a dying / ragdolling enemy: out of the guard table before npc-die / FireAttack
            if (const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(npc))) ClearGuardedEnemy(o, EnemyProcessId(o));
            // Every pose / anim stream that writes into this NPC's joints stops FIRST: a pose still being
            // applied while the death path runs is what the engine's rigid-body handle guard rejected.
            const bool wasExecVictim = (npc == g_rvNpc);
            // frames of the partner's death / execution pose written onto our copy since its stream began
            const long posedFrames = wasExecVictim ? NetTakeVictimPoseApplied() : 0;
            if (npc == g_rxAnimNpc) StopRxEnemyAnim();   // never replay onto a dying NPC
            if (wasExecVictim) {
                // a posed copy keeps its last streamed pose (applied up to 250 ms after the last packet) until
                // the ragdoll below has it -- clearing it first snapped the copy back to its own standing animation
                if (posedFrames > 0) { g_rvDying = npc; g_rvDyingMs = GetTickCount64(); }
                else NetClearRemoteVictimPose();
                net::hooks::SetGuardedReplayEnemy(0);
                g_rvNpc = 0;
            }
            DropCombatPoseCaches(npc);
            const uintptr_t target = static_cast<uintptr_t>(DcManager::LookupObject(npc));
            const uintptr_t player = static_cast<uintptr_t>(DcManager::LookupObject(SID("player")));
            bool killed = false;
            // an Infected copy whose AI runs on the partner's PC: a death cloud it makes here is harmless (the owner's relays)
            if (target && !OwnedHere(npc) && IsOfClass(target, kRvaInfectedClassId)) RememberHarmlessCopy(target);
            // A script-mode follower (its AI is off, we move it) or a just-finished execution victim is
            // killed directly via npc-die: no FireAttack launch impulse on an already-limp body.
            const bool follower = IsScriptModeFollower(npc);
            // the attack below is credited to OUR player; with the "melee kills restore health" card modifier (entity
            // CF3593DB7896A31C: a kill credited to 'player while we hold a melee weapon heals us) the partner's kill healed us too
            const bool meleeHealCard = ENTITY::DOES_EXIST(0xCF3593DB7896A31Cull);
            // gambits "kill the highlighted enemy / two enemies first" (ss-challenge-kill-highlighted-enemy-1 D6549CD5417A0FA9,
            // ...-two-enemies-1 05F8DFEAB5DE020E) go 'failed on an npc-died whose attacker is 'player and whose victim is not highlighted
            // HERE (the highlight set is picked per PC). A partner kill credited to OUR player failed our gambit (Marlene: whole reward lost)
            const bool highlightGambit = ENTITY::DOES_EXIST(0xD6549CD5417A0FA9ull) || ENTITY::DOES_EXIST(0x05F8DFEAB5DE020Eull);
            // trials ss-meta-abby-all-melee-1 / -lev-all-bow-kills-1 / -tommy-headshots-1 fail for the encounter on an
            // npc-died whose attacker is 'player and whose weapon is not melee / bow / a headshot: a partner kill lost them for us
            const bool strictTrial = ENTITY::DOES_EXIST(0x74EF87214996B5BDull) || ENTITY::DOES_EXIST(0x06E3E842924CC8D4ull)
                || ENTITY::DOES_EXIST(0x1218CA000B009970ull);
            // card "takedowns make you faster" and the hostage gambit: his kill, credited to our player, counted as ours
            const bool takedownCard = ENTITY::DOES_EXIST(0xB2F7B21509548308ull);   // ss-modifier-takedown-speed-increase
            const bool hostage = DC::BoolResult(DC::Call<"player-get-meatshield">());
            if (follower || wasExecVictim || meleeHealCard || highlightGambit || strictTrial || takedownCard || hostage) {
                ENTITY::SET_HEALTH(npc, 0.0f);
                // npc-die b3 = 1 skips the direction-less default death reaction (exe+634DAA: NpcHitCtrl vt+0xE0)
                // that played a generic fall over the partner's death; the engine's no-animation ragdoll follows instead
                const bool posed = posedFrames > 0;
                DC::Call<"npc-die">(npc, 0ull, 0ull, posed ? 1ull : 0ull, 0ull);
                killed = IsDead(npc);
                if (posed && killed && !StartDeathRagdollAt(target) && !IsRagdolling(npc)) DC::Call<"npc-die">(npc, 0ull, 0ull, 0ull, 0ull);   // refused: the old default death
                TO1_LOG("[enemies] the partner killed %016llX%s\n", static_cast<unsigned long long>(npc),
                    killed ? "" : " - WARNING: it did not die here, its health is 0 now");
                return;
            }
            if (target && player) {
                // a firearm (kind 0 is a bullet): with our own melee weapon the partner's kill scored "melee kill + 1" for us
                // (ss-score-manager 'npc-died: attacker 'player + a melee weapon def)
                const uint64_t weapon = SID("pistol-beretta");
                // normal lethal blow (not 1.0e6f, which launched ragdolls into the air)
                const float killDmg = coop::KillAttackDamage(ENTITY::GET_HEALTH(npc));
                // the blow comes from the killer's puppet (credited to our player, as ApplyHitWithReaction does),
                // so the engine's death reaction falls away from the partner who killed it, not from us (S3 G2b)
                net::engine::FireAttackEx(target, player, from ? from : player, weapon, killDmg, 0);
                killed = IsDead(npc) || EnemyHealth(npc) <= 0.0f;   // the return value means nothing
            }
            // The attack is refused for many story NPCs; npc-die is the engine's own death (the
            // call Twelve Weeks' puppet death ladder falls back to), zero health the last resort.
            const char* how = "";
            if (!killed) {
                ENTITY::SET_HEALTH(npc, 0.0f);
                DC::Call<"npc-die">(npc, 0ull, 0ull, 0ull, 0ull);
                killed = IsDead(npc);
                how = killed ? " (the replayed hit did not do it)" : " - WARNING: it did not die here, its health is 0 now";
            }
            TO1_LOG("[enemies] the partner killed %016llX%s\n", static_cast<unsigned long long>(npc), how);
        }

        // ------------------------------------------------------------------ partner hit reactions
        // A partner's hit used to only lower our copy's health, so an enemy being meleed stood
        // still until the killing blow. Gunshots and arrows need nothing more: the partner's
        // puppet replays them here and the replayed bullet / arrow already makes the enemy
        // react (with 0 damage). Everything else -- melee, explosions, thrown items -- is
        // replayed through the engine's own damage path, from the partner's character, so the
        // enemy plays a real hit reaction and turns on them; then the exact health is set.
        std::array<coop::wavecopy::PartnerShot, kMaxNetPlayers> g_lastPartnerShot{};   // per slot, g_clock
        // the puppet's replayed bullet is refused as friendly, so a partner's gunshot hit is replayed through
        // ApplyHitWithReaction (bullet first) -- at most once per enemy every kBulletReactCooldown (g_clock of the last one)
        constexpr float kBulletReactCooldown = 0.4f;     // was 0.6 s
        std::unordered_map<StringId64, float> g_lastBulletReact;
        float g_clock = 0.0f;                              // seconds, advanced by Tick (also followers)
        std::unordered_map<StringId64, float> g_hostHitAt;  // host, last health drop OUR player caused (TickDamage)
        constexpr float kShotWindow = 0.75f;               // a hit this soon after a shot was the shot

        uintptr_t PuppetOf(uint8_t slot)
        {
            for (NetPlayer& p : NetPlayers::Remotes())
                if (p.netSlot == slot && p.npcSid && ENTITY::DOES_EXIST(p.npcSid))
                    return static_cast<uintptr_t>(DcManager::LookupObject(p.npcSid));
            return 0;
        }

        // gambit "kill a brute using only melee attacks": any replayed bullet or blow of the partner on the brute fails it for us
        bool MeleeOnlyBrute(StringId64 npc)
        {
            constexpr StringId64 kGambit = 0x35349B85F383F879ull;
            return ENTITY::DOES_EXIST(kGambit) && static_cast<StringId64>(DC::Call<"get-script-state">(kGambit)) == SID("tracking")
                && DC::Call<"npc-get-character-class">(npc) == 16;
        }

        // `attacker` = who the enemy should react to (0: just a flinch). firstType: 1 = melee first, then bullet;
        // 0 = bullet first, then melee (a partner's gunshot).
        void ApplyHitWithReaction(StringId64 npc, float newHealth, uintptr_t attacker, int firstType = 1)
        {
            const float local = EnemyHealth(npc);
            const uintptr_t target = static_cast<uintptr_t>(DcManager::LookupObject(npc));
            const uintptr_t player = static_cast<uintptr_t>(DcManager::LookupObject(SID("player")));
            bool reacted = false;
            // an enemy whose melee action pairs it with OUR player (a grab / mash struggle, exe+63E390) gets
            // no injected Attack and no flinch: the Attack is credited to our player, the grab's own victim (no native
            // case; the host crashed right after one at the Rat King). Health only.
            const bool paired = DC::Call<"npc-in-melee-with-player?">(npc) == 1 || (g_pulled.him && npc == g_pulled.npc);   // or the partner's copy, in the game's own rescue
            if (!attacker) attacker = player;              // no puppet: the hit comes from us
            if (!paired && !MeleeOnlyBrute(npc) && target && attacker && player && std::isfinite(local) && local > 1.0f) {
                uint64_t weapon = net::engine::GetPlayerWeaponId(player);
                // ss-modifier-melee-pickup-npc-fire: the pipe in OUR hand set the partner's victim on fire
                if (!weapon || ENTITY::DOES_EXIST(0xA77497DE5EEF98C4ull)) weapon = SID("pistol-beretta");
                // small damage: enough for the hit reaction (a stumble needs 10); reactionOnly below keeps it
                // from killing; the real health is set right after
                const float dmg = (std::min)(local - newHealth, 10.0f);
                // Credited to our player (an attack from the partner's puppet -- an NPC that
                // borrowed an enemy spawner -- counts as friendly and is refused), placed at the
                // partner so the enemy reacts towards them. The dispatch's return value means
                // nothing: an attack landed if the health dropped. Melee first, bullet fallback.
                const int first = firstType == 0 ? 0 : 1;
                const int types[2] = { first, 1 - first };
                const RatKingReplay noShare(npc);
                net::hooks::AllowReplayDamage(true, target);
                for (int t : types) {
                    net::engine::FireAttackEx(target, player, attacker, weapon, dmg, t);
                    if (EnemyHealth(npc) < local - 0.01f) { reacted = true; break; }
                }
                net::hooks::AllowReplayDamage(false);
            }
            if (!reacted && !paired) DC::Call<"npc-flinch">(npc);
            if (!IsDead(npc)) ENTITY::SET_HEALTH(npc, newHealth);
        }

        // ------------------------------------------------------------------ melee reaction animations
        // SENDER: the enemy our melee hit landed on is captured on the anim engine's enemy channel
        // and streamed for kStreamSec after the newest hit (each hit extends it).
        constexpr float kStreamSec = 2.0f;
        // A finisher (stealth kill, execution) kills at once but the victim plays its half of the
        // paired animation for seconds. Its death is streamed too, and the kill is only reported
        // to the partner once that stream ends (so the partner's copy plays the same death
        // instead of dropping at the first frame).
        StringId64 g_txAnimNpc = 0;
        float      g_txAnimUntil = 0.0f;
        uint32_t   g_txAnimSeq = 0;

        void StopTxEnemyAnim()
        {
            if (!g_txAnimNpc) return;
            NetSetEnemyCaptureSource(0);
            g_txAnimNpc = 0;
        }

        // A dead enemy whose body has gone to ragdoll physics: its death animation is over.
        // (Ragdoll composite at obj+0x898 -> controller +0x140 -> "on" byte +0x44, as NetPlayer uses.)
        bool IsRagdolling(StringId64 npc)
        {
            const uintptr_t obj = static_cast<uintptr_t>(DcManager::LookupObject(npc));
            if (!obj) return false;
            const uintptr_t comp = Rd<uintptr_t>(obj + 0x898);
            const uintptr_t ctrl = comp ? Rd<uintptr_t>(comp + 0x140) : 0;
            return ctrl && Rd<uint8_t>(ctrl + 0x44) != 0;
        }

        // TickDamage holds back the kill of the enemy whose finisher death is still streaming.
        // (No longer used: holding the kill until the death animation ended made melee kills reach
        // the partner 0.5-1.8 s late. A kill is now sent the moment it happens, see below.)
        // ---- execution / stealth-grab victim (pose streaming)
        // ATTACKER: the enemy our execution hit killed. Its finished pose and placement go to the
        // partner ~30 times a second while it plays its half of the execution; its kill is held
        // until its body goes limp (or 6 s), so it does not drop dead at the start over there.
        StringId64 g_vpNpc = 0;
        bool       g_vpIsGrab = false;                     // true while streaming a live client grab (not yet a kill)
        std::unordered_map<StringId64, uint8_t> g_hostAlert;   // host: alert level on the partner's copy (TickAggroSplit)
        std::unordered_set<StringId64> g_clientOwnedHost;      // host: enemies delegated to client AI (host follows client's 30 Hz pose)
        std::unordered_set<StringId64> g_clientOwnedLocal;     // client: enemies currently running real native AI on the client
        std::unordered_set<StringId64> g_ownedDeadLocal;       // client: died while client-owned (their death bomb is still ours to send)
        int g_authLogs = 0;
        // friendly AI companion sync (Dina / Yara / Jesse / Joel / Tommy / Manny / Mel / Lev)
        StringId64 g_localBuddySid = 0;
        uint64_t   g_localBuddyLook = 0;
        uint64_t   g_localBuddyWeapon = 0;
        uint8_t    g_localBuddyFlags = 0;
        float      g_localBuddySentAt = -100.0f;
        float      g_localBuddyAcc = 0.0f;
        StringId64 g_localBuddyGrappler = 0;                   // enemy currently grappling our local companion

        StringId64 g_remoteBuddySenderSid = 0;
        uint64_t   g_remoteBuddyLook = 0;
        uint64_t   g_remoteBuddyWeapon = 0;
        uint64_t   g_remoteBuddyWpnSaid = 1;          // what the log said last: weapon id ^ in hand (1 = nothing yet)
        uint8_t    g_remoteBuddyFlags = 0;
        bool       g_remoteBuddyAlive = false;
        bool       g_remoteBuddyHavePos = false;
        float      g_remoteBuddyPos[3] = {};
        float      g_remoteBuddySpeed = -1.0f;        // its pace (m/s) while its pose stream is played, else -1
        float      g_remoteBuddyRot[4] = { 0.0f, 0.0f, 0.0f, 1.0f };
        uint64_t   g_remoteBuddyLookStartMs = 0;
        float      g_remoteBuddyWpnNext = 0.0f;
        float      g_remoteBuddyNockAt = 0.0f;        // its bow gets the next arrow then (0 = none due)
        float      g_remoteBuddySpawnNext = 0.0f;
        float      g_remoteBuddyRxAt = 0.0f;          // our clock at the partner's last NEVT_COOP_BUDDY
        float      g_remoteBuddyStaleAt = -1.0f;      // our copy of it went with our level here
        float      g_remoteBuddyWpnWait = 1.0f;       // until the next try while the copy's weapon model is not loaded
        float      g_remoteBuddyMeleeGuardAcc = 0.0f;
        // our copy of the partner's companion for the engine-thread hit relay (published by TickRemoteBuddy)
        WorkerActor g_rbCopy;                          // by id / name (was two addresses): the heap moves the copy
        std::atomic<StringId64> g_rbSid{ 0 };
        std::atomic<uint32_t>  g_rbEpoch{ 0 }, g_rbAtkPid{ 0 };
        std::atomic<uint8_t>   g_rbAtkKind{ 0 };
        std::atomic<uint64_t>  g_rbAtkWeapon{ 0 }, g_rbAtkAt{ 0 };
        bool       g_rbHidden = false;                         // npc-set-ignore 1 on the copy (partner's kBuddyFlagAiHidden)
        bool       g_rbMirror = false;                         // client: the "copy" is our OWN companion, mirroring the host's of the same name
        float      g_vpStart = 0.0f, g_vpNext = 0.0f;
        uint32_t   g_vpSeq = 0;
        int        g_vpPackets = 0;
        int        g_vpStill = 0;                              // packets in a row the streamed pose did not move
        int        g_vpMiss = 0;                               // pose reads in a row with no fresh capture
        bool       g_vpShotDeath = false;                      // StartDeathStream began it (not a grab / execution)
        bool       g_vpRollSent = false;                       // this victim's drop roll went out
        // keep the monotonic wire sequence, reset all pose evidence at a new phase.
        void ResetVictimTiming()
        {
            g_vpStart = g_clock;
            g_vpNext = 0.0f;
            g_vpPackets = g_vpStill = g_vpMiss = 0;
            g_vpShotDeath = false;
            g_vpRollSent = false;
        }
        // the victim channel is free, or a finished death may be cut for the next one
        bool VictimChannelFree() { return !g_vpNpc || coop::DeathStreamYields(g_vpShotDeath, g_clock - g_vpStart); }
        // client -> host bullet hit-zone queue (filled in hk_CoopBulletHit, drained on game thread)
        std::mutex g_localHitsLock;
        std::vector<LocalBulletHitCapture> g_localHits;
        // enemy throws captured by the projectile hooks (any thread), drained on the game thread
        constexpr int kThrowQueue = 16;
        std::mutex g_throwLock;
        EnemyThrowCapture g_throwQueue[kThrowQueue];
        int        g_throwQueueN = 0;
        thread_local bool g_inThrowReplay = false;            // our own replay call must not be captured again
        constexpr int kThrowReplayPids = 64;   // was 16 -- every partner-killed Infected copy takes a slot too, 16 deaths in 20 s evicted a live molotov / bomb replay
        std::atomic<uint32_t> g_throwReplayPid[kThrowReplayPids];
        std::atomic<uint64_t> g_throwReplayUntil[kThrowReplayPids];
        std::atomic<uint32_t> g_throwReplayNext{ 0 };
        // the held-grenade death drop (exe+488E9C) runs on BOTH PCs, and since the AI owner's grenade is also replayed on the copy -> two
        // bombs, the copy's with real damage. Copies of enemies whose AI runs on the other PC are listed here (stamped at 4 Hz
        // while they are followers, and at a partner kill) and emit no grenade of their own for 30 s after the last stamp.
        // Not the card "enemies drop bombs on death": its bombs have no thrower (exe+650FF0), each PC keeps its own
        // (worldsync hk_ExplosionSpawn, net-hooks ZeroCoopBlastDamage). Game thread writes, any thread reads.
        constexpr int kMuteGrenadePids = 64;
        constexpr uint64_t kMuteGrenadeMs = 30000;
        std::atomic<uint32_t> g_muteGrenadePid[kMuteGrenadePids];
        std::atomic<uint64_t> g_muteGrenadeUntil[kMuteGrenadePids];
        std::atomic<uint32_t> g_mutedGrenades{ 0 };
        uint32_t g_mutedGrenadesLogged = 0;
        uint64_t g_muteStampNextMs = 0;
        void StampMuteGrenade(uint32_t pid, uint64_t until)
        {
            if (!pid) return;
            int slot = -1;
            for (int i = 0; i < kMuteGrenadePids && slot < 0; ++i)
                if (g_muteGrenadePid[i].load(std::memory_order_relaxed) == pid) slot = i;
            if (slot < 0) {                                // the slot that expires first
                uint64_t oldest = UINT64_MAX;
                for (int i = 0; i < kMuteGrenadePids; ++i) {
                    const uint64_t u = g_muteGrenadeUntil[i].load(std::memory_order_relaxed);
                    if (u < oldest) { oldest = u; slot = i; }
                }
                g_muteGrenadeUntil[slot].store(0, std::memory_order_relaxed);   // a reader never pairs the new pid with the old time
                g_muteGrenadePid[slot].store(pid, std::memory_order_relaxed);
            }
            g_muteGrenadeUntil[slot].store(until, std::memory_order_relaxed);
        }
        bool GrenadeMutedPid(uint32_t pid)
        {
            if (!pid) return false;
            const uint64_t now = GetTickCount64();
            for (int i = 0; i < kMuteGrenadePids; ++i)
                if (g_muteGrenadePid[i].load(std::memory_order_relaxed) == pid && g_muteGrenadeUntil[i].load(std::memory_order_relaxed) > now)
                    return true;
            return false;
        }
        void MuteDeathGrenade(StringId64 npc)          // game thread: a death whose AI owner is the other PC
        {
            if (!npc || (net::session::IsHost() ? g_clientOwnedHost.count(npc) == 0 : g_clientOwnedLocal.count(npc) != 0)) return;   // our AI: ours throws
            if (const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(npc))) StampMuteGrenade(EnemyProcessId(o), GetTickCount64() + kMuteGrenadeMs);
        }
        void ClearMuteGrenade(uintptr_t obj)           // game thread: this enemy's AI just moved to this PC
        {
            const uint32_t pid = obj ? EnemyProcessId(obj) : 0;
            for (int i = 0; pid && i < kMuteGrenadePids; ++i)
                if (g_muteGrenadePid[i].load(std::memory_order_relaxed) == pid) g_muteGrenadeUntil[i].store(0, std::memory_order_relaxed);
        }
        int        g_throwRxLogs = 0;
        // this copy's explosion / gas / fire attacks are dropped here for 20 s (the list, IsThrowReplayAttacker)
        void RememberHarmlessCopy(uintptr_t obj, uint32_t ms)
        {
            const uint32_t pid = obj ? EnemyProcessId(obj) : 0;
            if (!pid) return;
            const uint32_t slot = g_throwReplayNext.fetch_add(1, std::memory_order_relaxed) % kThrowReplayPids;
            g_throwReplayUntil[slot].store(0, std::memory_order_relaxed);
            g_throwReplayPid[slot].store(pid, std::memory_order_relaxed);
            g_throwReplayUntil[slot].store(GetTickCount64() + ms, std::memory_order_relaxed);
        }
        // Infected_ThrowProjectile exe+5A1C00 ends by killing the held sac (handle {ref, pid} at infected
        // +0x8470, Process_KillHandle exe+1341480) and clearing it; our replay throws through ThrowProjectileCore instead.
        void DropHeldSac(uintptr_t copy)
        {
            using KillHandleFn = void(__fastcall*)(const void*);
            struct { uintptr_t ref; uint32_t pid; uint32_t hi; } h{};
            if (!IsOfClass(copy, kRvaInfectedClassId) || !SafeRW(copy + 0x8470, &h, sizeof h, false) || !h.ref || !h.pid) return;
            __try { GameFn<KillHandleFn>(0x1341480)(&h); }         // checks ref / pid itself
            __except (EXCEPTION_EXECUTE_HANDLER) { return; }
            Wr<uintptr_t>(copy + 0x8470, 0);
            Wr<uint32_t>(copy + 0x8478, 0);
        }
        // PARTNER: the enemy our copy of which is being posed (g_rvNpc is declared above)
        float      g_rvLast = 0.0f;
        float      g_rvPos[3] = {}, g_rvRot[4] = {};
        float      g_rvQ[kCoopPoseJoints][4] = {}, g_rvT0[3] = {};   // its last streamed pose (death hold)
        int        g_rvN = 0;

        bool KillReportHeld(StringId64 npc) { return npc && npc == g_vpNpc; }

        // A partner kill or competing host grab must end the local victim stream. ApplyDeath clears g_localGrabNpc, so TickLocalGrab never
        // saw the grab end (client 18:17:06: the host shot C96E5488.. out of the friend's grab; the dead body was streamed 20 s / 520
        // packets as "grab timeout", holding the one victim channel: no death stream for any other enemy meanwhile).
        void EndGrabStreamOn(StringId64 npc)
        {
            if (!npc || npc != g_vpNpc || !g_vpIsGrab) return;
            TO1_LOG("[grab] ours on %016llX ended: the partner has it now\n", static_cast<unsigned long long>(npc));
            NetSetVictimCaptureObj(0);
            g_vpNpc = 0;
            g_vpIsGrab = false;
        }

        void TickTxEnemyAnim()
        {
            // in No Return the melee target is still tracked (execution -> victim pose, instant kill
            // report, combat-pose channel priority) but no raw AnimCmdList is captured or sent.
            const bool legacy = coop::ShouldSendLegacyMeleeAnim(coop::InNoReturn());
            if (const uintptr_t victim = net::hooks::TakeLocalMeleeVictim()) {
                StringId64 hit = 0;
                for (StringId64 npc : FEDRA::GET_ALL_ENEMIES())
                    if (npc && static_cast<uintptr_t>(DcManager::LookupObject(npc)) == victim) { hit = npc; break; }
                if (hit && !IsPuppet(hit)) {
                    if (hit != g_txAnimNpc) {
                        StopTxEnemyAnim();
                        g_txAnimNpc = hit;
                        if (legacy) NetSetEnemyCaptureSource(hit);
                    }
                    g_txAnimUntil = g_clock + kStreamSec;
                }
            }
            if (!g_txAnimNpc) return;
            if (g_clock > g_txAnimUntil) { StopTxEnemyAnim(); return; }
            if (!ENTITY::DOES_EXIST(g_txAnimNpc)) { StopTxEnemyAnim(); return; }
            if (IsDead(g_txAnimNpc)) {
                const StringId64 npc = g_txAnimNpc;
                // An execution / stealth kill: the victim's pose is streamed (TickVictimPose) and
                // its kill follows when that ends.
                const uint64_t ex = net::hooks::LastLocalExecutionMs();
                // session receive or TickCombatStream may already be streaming this death.
                // sent the kill 1 ms into a 34-packet death and 21 ms into a 91-packet one.
                const auto plan = coop::PlanMeleeDeath(npc, g_vpNpc, g_vpIsGrab, ex && GetTickCount64() - ex < 1000);
                if (plan == coop::MeleeDeath::KeepDeath || plan == coop::MeleeDeath::FinishGrab) {
                    if (plan == coop::MeleeDeath::FinishGrab) {
                        g_vpIsGrab = false;
                        ResetVictimTiming();   // capture already points at the dying enemy
                    }
                    StopTxEnemyAnim();
                    return;
                }
                if (plan == coop::MeleeDeath::StartExecution && net::session::IsRunning()) {
                    if (const uintptr_t obj = static_cast<uintptr_t>(DcManager::LookupObject(npc))) {
                        g_vpNpc = npc;
                        g_vpIsGrab = false;
                        ResetVictimTiming();
                        NetSetVictimCaptureObj(obj, EnemyProcessId(obj));
                        StopTxEnemyAnim();
                        return;
                    }
                }
                // the partner sees this enemy on one of our combat-pose channels: its death plays there from our pose
                if (StartDeathStream(npc, "our melee hit")) { StopTxEnemyAnim(); return; }
                // Killed by our hit: tell the partner NOW (not on the next damage tick, and not
                // after the death animation), so it dies on their screen at the same moment.
                Known& k = g_known[npc];
                if (!k.dead) {
                    coop::loot::OnLocalEnemyDied(npc);         // the partner's copy gets our drop roll before the kill
                    std::vector<CoopEnemyEntry> kill{ { npc, 0.0f, 1 } };
                    FlushDamage(kill);
                    k.dead = true;
                    k.health = 0.0f;
                    TO1_LOG("[enemies] we killed %016llX (melee)\n", static_cast<unsigned long long>(npc));
                }
                StopTxEnemyAnim();
                return;
            }
            if (!legacy) return;

            static CoopEnemyAnimPayload pkt;
            uint32_t skelId = 0;
            const size_t room = kCoopEnemyAnimMaxWire - kCoopEnemyAnimHeader;
            const uint16_t bits = NetGetEnemyAnimCmdsRaw(pkt.data, static_cast<uint16_t>(room), &skelId);
            if (!bits || !skelId) return;
            pkt.npc = g_txAnimNpc;
            {
                const Transform t = LOCATOR::GET_TRANSFORM(g_txAnimNpc);
                pkt.pos[0] = t.Position.x; pkt.pos[1] = t.Position.y; pkt.pos[2] = t.Position.z;
                pkt.rot[0] = t.Rotation.x; pkt.rot[1] = t.Rotation.y; pkt.rot[2] = t.Rotation.z; pkt.rot[3] = t.Rotation.w;
            }
            pkt.seq = ++g_txAnimSeq;
            pkt.skelId = skelId;
            pkt.sendMs = NetAnimClockMs();
            NetGetObjectSpine(g_txAnimNpc, pkt.spine);
            pkt.bits = bits;
            net::session::SendCoopEnemyAnim(&pkt, kCoopEnemyAnimHeader + (bits + 7u) / 8u);
        }

        // RECEIVER: replay slot kRxAnimSlot (never a real player's slot in a 2-player game) on
        // our copy of the enemy, with that enemy's own rig; released kRxTimeout after the
        // stream stops, or before the enemy is killed here.
        constexpr int   kRxAnimSlot = kMaxNetPlayers - 1;
        constexpr float kRxTimeout = 0.4f;
        float g_rxAnimLast = 0.0f;
        bool  g_rxHavePlace = false;
        float g_rxPos[3] = {}, g_rxRot[4] = {};

        void StopRxEnemyAnim()
        {
            if (!g_rxAnimNpc) return;
            net::hooks::SetGuardedReplayEnemy(0);
            NetClearRemoteAnim(kRxAnimSlot, true);
            NetClearSlotOwnRig(kRxAnimSlot);
            NetSetSlotStreamAlive(kRxAnimSlot, false);
            g_rxAnimNpc = 0;
        }

        void TickRxEnemyAnim()
        {
            if (!g_rxAnimNpc) return;
            if (!ENTITY::DOES_EXIST(g_rxAnimNpc)) { StopRxEnemyAnim(); return; }
            if (IsDead(g_rxAnimNpc)) { StopRxEnemyAnim(); return; }
            if (g_clock - g_rxAnimLast > kRxTimeout) { StopRxEnemyAnim(); return; }
            // placed where the sender's enemy is (a finisher pulls the victim next to the attacker),
            // with the partner-copy body guards so the engine does not move it back
            if (g_rxHavePlace) net::hooks::SetGuardedReplayEnemy(static_cast<uintptr_t>(DcManager::LookupObject(g_rxAnimNpc)));
            if (g_rxHavePlace)
                LOCATOR::SET_OBJECT_LOCATOR(g_rxAnimNpc, MEMORY::ALLOC_BOUND_FRAME(
                    Vector3{ g_rxPos[0], g_rxPos[1], g_rxPos[2] }, Quaternion{ g_rxRot[0], g_rxRot[1], g_rxRot[2], g_rxRot[3] }));
        }

        // EpochOk and SetEncounterEpoch scope this queue to one encounter.
        constexpr size_t kMaxPreKilled = 256;
        std::unordered_map<StringId64, float> g_partnerPreKilled;   // when the kill came
        void KillPreKilled(StringId64 npc, const char* where);
        void SendKillNow(StringId64 npc, const char* why);

        void TickDamage(float dt)
        {
            if (!g_encEpoch && coop::InNoReturn()) return;
            g_dmgAccum += dt;
            if (g_dmgAccum < kDamageInterval && (g_partnerPreKilled.empty() || !net::session::IsHost())) return;
            g_dmgAccum = 0.0f;

            std::vector<CoopEnemyEntry> changes;
            std::vector<StringId64> seen;
            for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc)) continue;
                seen.push_back(npc);
                // Only resolve against the actual enemy roster, before first
                // sight, damage sampling or authority assignment on the host.
                if (!g_partnerPreKilled.empty() && net::session::IsHost() && g_partnerPreKilled.count(npc)) {
                    KillPreKilled(npc, "host spawn");
                    continue;
                }
                const float h = EnemyHealth(npc);
                const auto rawDead = DC::Call<"character-is-dead?">(npc);
                if (rawDead == ~0ull || !std::isfinite(h)) continue;
                const bool dead = coop::hurtguard::ConfirmEnemyDeath(rawDead);

                auto it = g_known.find(npc);
                if (it == g_known.end()) {
                    Known& n = g_known[npc] = { h, coop::FirstSightDeathReported(dead, KillReportHeld(npc)) };
                    n.seenAt = g_clock;
                    continue;
                }
                Known& k = it->second;
                if (npc == g_bossDeathNpc) continue;            // the partner's kill; our death cinematic finishes it (k stays dead: never echoed)
                const bool newlyDead = dead && !k.dead;
                if (newlyDead && KillReportHeld(npc)) continue;   // its finisher death is still streaming
                const bool script = ScriptTookHealth(npc, k);   // the Rat King's own cut to 500 comes on both PCs: not sent
                const bool hurt = !dead && !k.dead && !(script && npc == kBossRk) && k.damage.Capture(k.health, h);
                if (newlyDead || hurt) {
                    if (newlyDead) {
                        if (const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(npc))) ClearGuardedEnemy(o, EnemyProcessId(o));
                        DropCombatPoseCaches(npc);
                        coop::loot::OnLocalEnemyDied(npc);     // before FlushDamage: the partner's copy must get the roll before the kill
                    }
                    changes.push_back({ npc, h, static_cast<uint8_t>(dead ? 1 : script ? 2 : 0), k.damage.sent });
                    if (hurt && net::session::IsHost()) g_hostHitAt[npc] = g_clock;   // hit-threat pull to the host
                    if (newlyDead) TO1_LOG("[enemies] we killed %016llX (its last %.0f health)\n", static_cast<unsigned long long>(npc), k.health);
                }
                k.health = h;
                k.dead = dead;
            }

            // A killed enemy leaves all-enemy-npcs right away, so it is usually never seen above
            // in a dead state. Every enemy we knew alive that is no longer listed is checked
            // directly: still there and dead (or at 0 health) -> that is a kill to report.
            for (auto& [npc, k] : g_known) {
                if (k.dead || std::find(seen.begin(), seen.end(), npc) != seen.end()) continue;
                if (KillReportHeld(npc)) continue;                // reported when its finisher stream ends
                if (!ENTITY::DOES_EXIST(npc)) continue;            // despawned by a script: not a kill
                if (coop::hurtguard::ConfirmEnemyDeath(DC::Call<"character-is-dead?">(npc)) || EnemyHealth(npc) <= 0.0f) {
                    if (const auto o = static_cast<uintptr_t>(DcManager::LookupObject(npc))) ClearGuardedEnemy(o, EnemyProcessId(o));
                    DropCombatPoseCaches(npc);
                    coop::loot::OnLocalEnemyDied(npc);
                    changes.push_back({ npc, 0.0f, 1 });
                    TO1_LOG("[enemies] we killed %016llX\n", static_cast<unsigned long long>(npc));
                    k.dead = true;
                    k.health = 0.0f;
                }
            }
            if (!changes.empty()) FlushDamage(changes);
        }

        // ------------------------------------------------------------------ host: positions out
        float g_posAccum = 0.0f;
        constexpr float kPositionInterval = 1.0f / 30.0f;  // 30 Hz (was 15)

        float YawOf(const Quaternion& q)
        {
            return std::atan2(2.0f * (q.w * q.y + q.x * q.z), 1.0f - 2.0f * (q.y * q.y + q.x * q.x));
        }

        // M3.76: npc-has-weapon-in-hand?(npc) (exe+63DAC0: reads the npc argument, true when its
        // vtable[0xD40] weapon getter returns one).
        bool WeaponInHand(StringId64 npc) { return DC::Call<"npc-has-weapon-in-hand?">(npc) != 0; }

        // npc-get-weapon(npc) (exe+63CB10): the weapon symbol it holds, 0 for none (and for
        // the ~0 a missing native would answer).
        uint64_t WeaponOf(StringId64 npc)
        {
            const uint64_t w = DC::Call<"npc-get-weapon">(npc);
            return w == ~0ull ? 0 : w;
        }

        // host: each living enemy's weapon, sent when it changes (about 2 Hz), so the
        // partner's copy can hold the same one. No Return encounters only (campaign unchanged).
        std::unordered_map<StringId64, uint64_t> g_hostEnemyWeapon;
        float g_weaponAccum = 0.0f;
        constexpr float kWeaponInterval = 0.5f;

        using EnemyRoster = coop::wavecopy::TickRoster<StringId64>;

        void TickHostWeapons(float dt, EnemyRoster& roster)
        {
            g_weaponAccum += dt;
            if (g_weaponAccum < kWeaponInterval) return;
            g_weaponAccum = 0.0f;
            if (!g_encEpoch || !coop::InNoReturn()) return;
            for (StringId64 npc : roster.Get(FEDRA::GET_ALL_ENEMIES)) {
                if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc)) continue;
                if (net::session::IsHost() ? g_clientOwnedHost.count(npc) != 0 : g_clientOwnedLocal.count(npc) == 0) continue;   // the AI owner's weapon only
                if (IsDead(npc)) { g_hostEnemyWeapon.erase(npc); continue; }
                const uint64_t w = WeaponOf(npc);
                if (!w) continue;
                uint64_t& prev = g_hostEnemyWeapon[npc];
                if (w == prev) continue;
                prev = w;
                const CoopEnemyWeaponEvent e{ g_encEpoch, npc, w };
                net::session::SendEvent(NEVT_COOP_ENEMY_WEAPON, e);
            }
        }

        // spawner+0x50 -> its name, sanitized; "" when unreadable
        void ReadSpawnerName(uintptr_t spawner, char (&name)[65])
        {
            const uintptr_t spNamePtr = spawner ? Rd<uintptr_t>(spawner + 0x50) : 0;
            char raw[128] = {};
            // CopyJointName zeroes raw[0] on any fault and always NUL-terminates raw even if a
            // non-faulting name exceeds 127 bytes; SanitizeSpawnerName clamps cleanly to 64 chars.
            if (spNamePtr && (CopyJointName(reinterpret_cast<const char*>(spNamePtr), raw, sizeof(raw)) || raw[0] != 0))
                coop::wavecopy::SanitizeSpawnerName(raw, name, sizeof(name));
        }

        void TickHostPositions(float dt, EnemyRoster& roster)
        {
            g_posAccum += dt;
            if (g_posAccum < kPositionInterval) return;
            g_posAccum = 0.0f;

            const Vector3 me = LOCATOR::GET_TRANSFORM(SID("player")).Position;
            struct Item { float d2; CoopEnemyState s; };
            std::vector<Item> items;
            std::unordered_set<StringId64> emitted;
            auto emitEnemy = [&](StringId64 npc) {
                if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || !emitted.insert(npc).second) return;
                const Transform t = LOCATOR::GET_TRANSFORM(npc);
                if (!std::isfinite(t.Position.x) || !std::isfinite(t.Position.y) || !std::isfinite(t.Position.z)) return;
                CoopEnemyState s{};
                s.npc = npc;
                s.pos[0] = t.Position.x; s.pos[1] = t.Position.y; s.pos[2] = t.Position.z;
                s.yaw = YawOf(t.Rotation);
                s.flags = IsDead(npc) ? 1 : 0;
                if (!(s.flags & 1) && WeaponInHand(npc)) s.flags |= 2;   // M3.76: bit1 = weapon in hand
                if (!(s.flags & 1)) {                          // bit2-4 = alert level on the partner's copy
                    const auto a = g_hostAlert.find(npc);
                    if (a != g_hostAlert.end()) s.flags = coop::PackHostAlert(s.flags, a->second);
                    if (DC::Call<"npc-is-stunned?">(npc) == 1 || DC::Call<"npc-is-stunned-knee?">(npc) == 1)
                        s.flags |= coop::kEnemyFlagHostStunned;   // the partner may grab it
                    if (g_clientOwnedHost.count(npc) != 0)
                        s.flags |= coop::kEnemyFlagClientOwned;   // client runs native AI for this enemy
                }
                const float dx = t.Position.x - me.x, dy = t.Position.y - me.y, dz = t.Position.z - me.z;
                items.push_back({ dx * dx + dy * dy + dz * dz, s });
            };
            for (StringId64 npc : roster.Get(FEDRA::GET_ALL_ENEMIES)) emitEnemy(npc);
            // client-owned enemies in script mode may drop out of GET_ALL_ENEMIES -- keep emitting them
            for (StringId64 npc : g_clientOwnedHost) emitEnemy(npc);
            if (items.empty()) return;
            std::sort(items.begin(), items.end(), [](const Item& a, const Item& b) { return a.d2 < b.d2; });

            static CoopEnemiesPayload p;
            p.count = static_cast<uint16_t>((std::min)(items.size(), static_cast<size_t>(kMaxCoopEnemyStates)));
            for (uint16_t i = 0; i < p.count; ++i) p.enemies[i] = items[i].s;
            const size_t body = offsetof(CoopEnemiesPayload, enemies) + p.count * sizeof(CoopEnemyState);
            static uint8_t wire[sizeof(uint32_t) + sizeof(CoopEnemiesPayload)];
            std::memcpy(wire, &g_encEpoch, sizeof(uint32_t));
            std::memcpy(wire + sizeof(uint32_t), &p, body);
            net::session::SendCoopEnemies(wire, sizeof(uint32_t) + body);
        }

        // ------------------------------------------------------------------ partner: followers
        struct Follower {
            float targetPos[3] = {};
            float targetYaw = 0.0f;
            bool  haveTarget = false;
            float fromPos[3] = {};                         // drawn position when targetPos arrived (FollowLerpU)
            float targetAt = -100.0f;                      // g_clock when targetPos arrived
            float stepSecs = 1.0f / 30.0f;                 // measured packet interval
            float pairU = -1.0f;                           // its pose stream is played (TickCombatPlayout): the place between fromPos and targetPos, else -1
            float fromYaw = 0.0f;                          // facing at fromPos, only while played
            int   placedBy = -1;                           // last tick: 1 = placed by its pose stream, 0 = by the position packets, -1 = not placed
            float place[3] = {};                           // where that was
            float gap[3] = {}, gapAt = 0.0f, gapSecs = 1.0f;   // how far off it the copy was when these places began; fades from gapAt in gapSecs
            float hostSpeed = 0.0f;                        // m/s of the host's enemy (horizontal)
            float runStep[3] = {}, runSpeed = 0.0f, runAt = -1.0f;   // the step its played stream was in, its m/s, g_clock then (RunOnStart)
            bool  aiOff = false;
            float lastSeen = 0.0f;                         // g_clock of the last host update
            float claimedAt = -100.0f;                     // g_clock when the host named it for the first time
            float clientTakeAt = -1.0f;                    // dies with the follower on release/reset
            float lastCmdGoal[3] = {};                     // last npc-move-to goal / speed mode
            int   lastCmdMode = -1;
            float lastCmdAt = -100.0f;
            float lastTurnAt = -100.0f;
            int   leashTries = 0;                          // leash removal attempts (see DropLeash), -1 = done
            float leashNext = 0.0f;
            uintptr_t proc = 0;                            // the copy's game object (a reload replaces it)
            uint32_t  pid = 0;                             // its ProcessId (obj+0x94): constant when heap compaction moves it
            float lastReplaced = -100.0f;
            bool  hostArmed = false;                       // M3.76: the host's enemy has its gun in hand
            float weaponNext = 0.0f;                       // next in-hand check
            uint64_t hostWeapon = 0;                       // the host's enemy holds this weapon (npc-get-weapon)
            uint64_t givenWeapon = 0;                      // the weapon npc-give-weapon was decided for (once per id)
            bool  snapped = false;                         // placed at the host's first position (see TickFollowers)
            uint8_t hostAlert = 0;                         // the host enemy's alert level on our player (0 = none)
            bool  hostStunned = false;                     // stunned on the host (grab allowed)
            bool  clientOwned = false;                     // client runs native AI for this enemy
            float hostDeadSince = -1.0f;                   // H4: g_clock when the host's stream first said dead (bit0), -1 = alive there
        };
        std::unordered_map<StringId64, Follower> g_followers;
        // where a streamed copy is drawn this frame: fromPos -> targetPos over one packet interval (coop::FollowLerpU)
        void FollowGoal(const Follower& f, float out[3])
        {
            const float u = f.pairU >= 0.0f ? f.pairU : coop::FollowLerpU(g_clock - f.targetAt, f.stepSecs);
            for (int i = 0; i < 3; ++i) out[i] = f.fromPos[i] + (f.targetPos[i] - f.fromPos[i]) * u;
        }
        // a new owner position. Starts from where the copy is drawn now (no jump on an early / late packet); `reset`
        // (first position, a hand-back) starts at the new one and TickFollowers' glide / snap close the gap as before.
        void SetFollowTarget(Follower& f, const float pos[3], bool reset)
        {
            if (f.haveTarget && !reset) {
                FollowGoal(f, f.fromPos);
                f.stepSecs = coop::FollowStepSecs(f.stepSecs, g_clock - f.targetAt);
            }
            else memcpy(f.fromPos, pos, sizeof(f.fromPos));
            memcpy(f.targetPos, pos, sizeof(f.targetPos));
            f.targetAt = g_clock;
            f.pairU = -1.0f;                               // a live stream takes it back this frame (TickCombatPlayout)
        }
        void RefreshVictimLease(StringId64 npc)
        {
            if (const auto it = g_followers.find(npc); it != g_followers.end()) it->second.lastSeen = g_clock;
        }
        // H4 (client): enemies the host's position stream has reported this epoch. One of them that is later neither
        // streamed nor in the host's alive list is dead / gone on the host (its kill never landed here).
        std::unordered_set<StringId64> g_hostClaimed;
        // the enemies that stood here when the session went. A rejoin after a lost connection comes back into the same round, so
        // they are kept until the next round or Hideout: one of them gone since is our kill, and Reconcile reports it.
        uint32_t g_keptEpoch = 0;
        std::unordered_set<StringId64> g_seenBefore;
        std::unordered_map<StringId64, float> g_deadHereSince;   // dead here, still on the host's list: g_alive.at when first seen so
        void KeepRound()
        {
            if (!g_encEpoch || g_encEpoch < g_keptEpoch) return;   // a rejoin counts from 1 for a moment, until it takes the host's epoch
            g_keptEpoch = g_encEpoch;
            for (const auto& [npc, k] : g_known) g_seenBefore.insert(npc);
        }
        bool StoodHere(StringId64 npc) { return g_keptEpoch == g_encEpoch && g_seenBefore.count(npc) > 0; }
        constexpr float kHostDeadHealSec = 1.0f;           // H4: host says dead this long, ours alive -> kill it here
        // NEVT_COOP_ENEMY_WEAPON as received, kept apart from g_followers (whose entries
        // come and go with the position stream). Cleared per encounter epoch and on Reset.
        std::unordered_map<StringId64, uint64_t> g_rxWeapon;
        constexpr float kFollowerTimeout = 3.0f;           // not in the host's list for 3 s -> leave it alone

        // Process pointers of the followers. Used by the co-op bullet-impact hook (a follower's
        // copied shots must not hurt anyone here). Followers are no longer pinned by the
        // root-locator guard: they walk with their own locomotion now.
        constexpr int kMaxFollowerPtrs = 64;
        std::atomic<uintptr_t> g_followerPtrs[kMaxFollowerPtrs];
        std::atomic<uint32_t>  g_followerPids[kMaxFollowerPtrs];   // same order; matches a follower whose object just moved

        // the followers we place ourselves, for net-hooks Guarded() (engine threads read these)
        constexpr int kMaxGuardedEnemies = 16;
        std::atomic<uintptr_t> g_guardedEnemyPtrs[kMaxGuardedEnemies];
        std::atomic<uint32_t>  g_guardedEnemyPids[kMaxGuardedEnemies];
        std::atomic<int>       g_guardedEnemyCount{ 0 };   // 0 = fast out for every other NPC

        // (Test #5: the client spawned Hunted Infected 1-5 s early and at the other door, let them run out on their
        // own AI, then the host's stream dragged them through walls): client, No Return encounter, an enemy of ours the
        // host has not reported (not a follower, not in its alive list) is parked -- AI off, meshes hidden -- until the
        // host's position stream claims it (TickFollowers snaps it there and shows it) or 12 s pass.
        struct HiddenUnclaimed {
            float    hiddenAt = 0.0f;                      // g_clock
            uint32_t shownBits = 0;                        // its sub-meshes that were up when hidden
            uint32_t pid = 0;                              // its ProcessId: a replaced object was never hidden
        };
        std::unordered_map<StringId64, HiddenUnclaimed> g_unclaimedHidden;
        std::unordered_set<StringId64> g_unclaimedDone;    // claimed or released this epoch: never parked again

        void UnhideUnclaimed(StringId64 npc, const char* why)
        {
            const auto it = g_unclaimedHidden.find(npc);
            if (it == g_unclaimedHidden.end()) return;
            const uintptr_t obj = ENTITY::DOES_EXIST(npc) ? static_cast<uintptr_t>(DcManager::LookupObject(npc)) : 0;
            const bool same = obj && (!it->second.pid || EnemyProcessId(obj) == it->second.pid);
            const bool shown = same && NetSetAllMeshesVisible(obj, true, &it->second.shownBits);
            if (g_clock - it->second.hiddenAt > 3.0f || (same && !shown))   // a short wait is normal
                TO1_LOG("[enemies] %016llX stayed hidden for %.1f s (%s)%s\n", static_cast<unsigned long long>(npc),
                    g_clock - it->second.hiddenAt, why, shown ? "" : same ? " - WARNING: could not be shown again" : " - it is gone");
            g_unclaimedHidden.erase(it);
            g_unclaimedDone.insert(npc);
        }

        void UnhideAllUnclaimed(const char* why)
        {
            while (!g_unclaimedHidden.empty()) UnhideUnclaimed(g_unclaimedHidden.begin()->first, why);
            g_unclaimedDone.clear();
        }

        int g_preKillLogs = 0;                             // per epoch, at most 32 queue / kill lines in all

        void KillPreKilled(StringId64 npc, const char* where)
        {
            g_partnerPreKilled.erase(npc);
            g_unclaimedHidden.erase(npc);                  // a parked one stays hidden: it dies out of sight
            g_unclaimedDone.insert(npc);
            g_known[npc] = { 0.0f, true };                 // FIRST: never echoed back as our own kill
            if (const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(npc))) ClearGuardedEnemy(o, EnemyProcessId(o));
            if (const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(npc)); o && IsOfClass(o, kRvaInfectedClassId)) RememberHarmlessCopy(o);
            MuteDeathGrenade(npc);                         // the host's bomb went off long ago
            ENTITY::SET_HEALTH(npc, 0.0f);
            DC::Call<"npc-die">(npc, 0ull, 0ull, 0ull, 0ull);
            if (++g_preKillLogs <= 400)
                TO1_LOG("[enemies] %016llX was already killed by the partner: removed %s%s\n", static_cast<unsigned long long>(npc),
                    where, IsDead(npc) ? "" : " - WARNING: it did not die, its health is 0 now");
        }

        bool IsScriptModeFollower(StringId64 npc)
        {
            const auto it = g_followers.find(npc);
            return it != g_followers.end() && it->second.aiOff;
        }

        void PublishFollowerPtrs()
        {
            int i = 0;
            const uint64_t nowMs = GetTickCount64();       // grenade mute stamps, 4 Hz
            const bool stamp = nowMs >= g_muteStampNextMs;
            if (stamp) g_muteStampNextMs = nowMs + 250;
            for (auto& [sid, f] : g_followers) {
                if (i >= kMaxFollowerPtrs) break;
                if (!f.aiOff || g_clientOwnedLocal.count(sid) != 0) continue;   // client-owned AI deals real native damage
                const uintptr_t ptr = static_cast<uintptr_t>(DcManager::LookupObject(sid));
                if (ptr && stamp) StampMuteGrenade(EnemyProcessId(ptr), nowMs + kMuteGrenadeMs);
                if (ptr) { g_followerPids[i].store(EnemyProcessId(ptr), std::memory_order_relaxed); g_followerPtrs[i++].store(ptr, std::memory_order_relaxed); }
            }
            if (i < kMaxFollowerPtrs && g_remoteBuddyCopySid && ENTITY::DOES_EXIST(g_remoteBuddyCopySid)) {
                const uintptr_t ptr = static_cast<uintptr_t>(DcManager::LookupObject(g_remoteBuddyCopySid));
                if (ptr) { g_followerPids[i].store(EnemyProcessId(ptr), std::memory_order_relaxed); g_followerPtrs[i++].store(ptr, std::memory_order_relaxed); }
            }
            for (; i < kMaxFollowerPtrs; ++i) { g_followerPtrs[i].store(0, std::memory_order_relaxed); g_followerPids[i].store(0, std::memory_order_relaxed); }
        }

        // Dogs (npc-*-dog-*): faster than the walk / run / sprint the copy can be steered with, so
        // an unstreamed dog copy fell 4 m behind and snapped forward over and over. Known by name.
        std::unordered_map<StringId64, bool> g_dogCache;
        bool IsDog(StringId64 npc)
        {
            auto it = g_dogCache.find(npc);
            if (it != g_dogCache.end()) return it->second;
            const char* n = NdGameSdk::Sidbase::g_bSidbaseAvailable ? NdGameSdk::Sidbase::StringIdToStringInternal(npc) : nullptr;
            char spawner[65] = {};
            if (!n || !*n || !std::strstr(n, "dog")) {
                const auto obj = static_cast<uintptr_t>(DcManager::LookupObject(npc));
                if (obj) ReadSpawnerName(Rd<uintptr_t>(obj + 0x150), spawner);
                if (!*spawner && (!n || !*n)) return false; // spawn not ready: retry
                if (*spawner) n = spawner;
            }
            // npc-res-dog-on-leash-N is a dog; npc-res-human-with-dog-N is its handler
            const bool dog = n && std::strstr(n, "dog") != nullptr && std::strstr(n, "human") == nullptr;
            g_dogCache[npc] = dog;
            return dog;
        }

        // ------------------------------------------------------------------ leashes
        // A leashed dog and its handler share a leash rope. On the host the handler lets the dog
        // go when the fight starts; our copies have their AI off, so ours never does, and the rope
        // stretched across the street while the dog (placed where the host's dog is) attacked
        // (M3.66 screenshots). So the joined player's copies drop their leash: exactly what the
        // game's own natives do (read out of tlou-ii.exe, M3.67):
        //   set-npc-leash-killed-when-not-attached (exe+64FF10): character -> class check
        //     (type id at exe+3DB0E28), leash handle at +0x7708 {object*, pid}, object+8 = the leash
        //     process (its pid at +0x94 must match) -> leash+0x32 = 1, leash+0x122B = flag;
        //   detach-leash (exe+62A470): leash -> class check (type id at exe+3D4F8C8) ->
        //     clear bit 2 of leash+0x1228 ("attached").
        // Every read is checked (class bits, pid), so a character without a leash is left alone.
        // 3DB0E28 is class "Human" (people only); it was named Character here, so the gore code below skipped every
        // Infected, our own player and every ProcessRagdoll (the object a dead enemy becomes, same SID). Registrations exe+14CC670.
        constexpr uintptr_t kRvaHumanClassId     = 0x3DB0E28;
        constexpr uintptr_t kRvaCharacterClassId = 0x93BE438;   // "Character": the class the gore natives themselves accept (exe+1CE5C50)
        constexpr uintptr_t kRvaLeashClassId     = 0x3D4F8C8;
        // M3.71 test: the two flags alone left the rope attached at both ends -- the leash only
        // removes itself on its "not attached" branch. What it calls there is the engine's
        // generic process kill (exe+1341470, 40+ callers: void(Process*)), so the copy's leash is
        // killed directly with it (after the same class / pid checks).
        constexpr uintptr_t kRvaKillProcess      = 0x1341470;
        using KillProcessFn = void(__fastcall*)(uintptr_t);

        bool IsOfClass(uintptr_t obj, uintptr_t classIdRva)
        {
            uint32_t id = 0;
            uintptr_t table = 0;
            uint64_t bits = 0;
            if (!SafeRW(g_base + classIdRva, &id, sizeof id, false) || !SafeRW(obj + 0x40, &table, sizeof table, false)) return false;
            if (!table || id > 4096) return false;
            if (!SafeRW(table + 0x28 + (id >> 6) * 8, &bits, sizeof bits, false)) return false;
            return ((bits >> (id & 63)) & 1) != 0;
        }

        // 1 = leash dropped, 0 = this character has no leash, -1 = could not read it (try later)
        int DropLeashOf(uintptr_t ch)
        {
            if (!ch || !IsOfClass(ch, kRvaHumanClassId)) return -1;
            uintptr_t hobj = 0, leash = 0;
            uint32_t hpid = 0, leashPid = 0;
            if (!SafeRW(ch + 0x7708, &hobj, sizeof hobj, false) || !SafeRW(ch + 0x7708 + 8, &hpid, sizeof hpid, false)) return -1;
            if (!hobj || !hpid) return 0;
            if (!SafeRW(hobj + 8, &leash, sizeof leash, false)) return -1;
            if (!leash) return 0;
            if (!SafeRW(leash + 0x94, &leashPid, sizeof leashPid, false)) return -1;
            if (leashPid != hpid) return 0;
            if (!IsOfClass(leash, kRvaLeashClassId)) return 0;
            uint8_t attached = 0;
            if (!Wr<uint8_t>(leash + 0x32, 1)                       // as set-npc-leash-killed-when-not-attached
                || !Wr<uint8_t>(leash + 0x122B, 1)                  // killed when not attached
                || !SafeRW(leash + 0x1228, &attached, 1, false)
                || !Wr<uint8_t>(leash + 0x1228, static_cast<uint8_t>(attached & ~0x04u)))   // as detach-leash
                return -1;
            const KillProcessFn kill = reinterpret_cast<KillProcessFn>(g_base + kRvaKillProcess);
            __try { kill(leash); }                                  // a CALL into the engine: the only __try left here
            __except (EXCEPTION_EXECUTE_HANDLER) { return -1; }
            return 1;
        }

        // Guest: try a few times (the leash may be spawned a moment after its character).
        void DropLeash(StringId64 npc, int& tries)
        {
            if (tries < 0 || tries >= 5) return;
            const int r = DropLeashOf(static_cast<uintptr_t>(DcManager::LookupObject(npc)));
            if (r == 1) {
                TO1_LOG("[leash] %016llX: leash removed from our copy (leash process killed)\n",
                    static_cast<unsigned long long>(npc));
                tries = -1;                                // done
            }
            else ++tries;
        }

        std::unordered_set<StringId64> g_inert;            // enemies TakeOver switched off here and nothing gave back yet

        // Switch the enemy's own brain off: from now on the owning peer's copy decides what it does.
        // perceive = a follower whose AI runs on the other PC still SEES our player here (deaf kept). Script mode 2 sets
        // tracker+0x38 bit 0 (exe+4E16F0 r8 = 1), the bit PostStimulus exe+6C3560 -> filter exe+6C5EA0 drops every stimulus on, so
        // npc-enable-perception goes after it. The engine's own meter / threat tone / rumble (exe+46C430 / 46C840, hud2 exe+F8A4F0)
        // read only that tracker entry for our player. Script mode keeps skills off: knowledge, no action.
        void TakeOver(StringId64 npc, bool perceive = false)
        {
            DC::Call<"npc-set-script-mode">(npc, 0x2, 0x1);   // same inert mode the partner puppet uses
            DC::Call<"npc-set-blind">(npc, perceive ? 0ull : 1ull);
            DC::Call<"npc-set-deaf">(npc, 1ull);
            g_inert.insert(npc);
            if (perceive) DC::Call<"npc-enable-perception">(npc);
        }

        // restore native TLOU2 AI cleanly (npc-set-script-mode 0 verified at exe+64A570 -> exe+4E17B0;
        // npc-set-blind/deaf clear [char+0x2AF1] bits 5 & 6).
        void ReleaseTakeOver(StringId64 npc, uint64_t awareLevel = 4ull)
        {
            DC::Call<"npc-set-script-mode">(npc, 0x0, 0x1);
            DC::Call<"npc-set-blind">(npc, 0ull);
            DC::Call<"npc-set-deaf">(npc, 0ull);
            g_inert.erase(npc);
            if (awareLevel > 0) DC::Call<"npc-make-aware-of">(npc, SID("player"), awareLevel, 0ull);
        }

        // the partner left mid-encounter (epoch 0 / session reset). The client's followers (host-run enemies) and parked
        // spawns were dropped from g_followers / g_unclaimedHidden without ReleaseTakeOver: they stood blind, deaf and scripted for the
        // rest of the fight (followers the host stopped streaming leave g_followers after 3 s the same way). Now they get their own AI
        // back, unaware (awareness 0: no free hunt on our player). Never a puppet (the partner's buddy copy is TakeOver'd too).
        void StopRunOn();
        void ReleaseAllInert()
        {
            StopRunOn();
            std::vector<StringId64> v(g_inert.begin(), g_inert.end());
            g_inert.clear();
            if (!coop::InNoReturn() || coop::InNoReturnHub()) return;
            int n = 0;
            for (StringId64 npc : v)
                if (npc && !IsPuppet(npc) && ENTITY::DOES_EXIST(npc) && !IsDead(npc)) {
                    ReleaseTakeOver(npc, 0ull);
                    ClearMuteGrenade(static_cast<uintptr_t>(DcManager::LookupObject(npc)));
                    ++n;
                }
            if (n) TO1_LOG("[enemies] partner gone mid-encounter: %d followed / parked enemy(s) run their own AI again\n", n);
        }

        float WrapAngle(float a)
        {
            while (a > 3.14159265f) a -= 6.28318531f;
            while (a < -3.14159265f) a += 6.28318531f;
            return a;
        }

        Quaternion YawQuat(float yaw) { return Quaternion{ 0.0f, std::sin(yaw * 0.5f), 0.0f, std::cos(yaw * 0.5f) }; }

        float Dist3(const float* a, const float* b)
        {
            const float dx = a[0] - b[0], dy = a[1] - b[1], dz = a[2] - b[2];
            return std::sqrt(dx * dx + dy * dy + dz * dz);
        }

        // Enemy animation sync. npc-move-to(npc, location, speed, 0, 0, 0, 0, 0) walks a scripted
        // NPC there with its own locomotion -- speed 0 walk, 1 run, 2 sprint (measured:
        // 2.2 / 5.3 / 5.9 m in 3 s; 3 is refused). So the copy is told where the host's
        // enemy is going at the host's pace and animates itself; it is only snapped there when it
        // falls more than 4 m behind, and turned on the spot to the host's facing when standing.
        // M3.73 (enemies teleported a lot on the joined player's screen): a copy more than 4 m
        // behind was teleported, and a lagging copy jumped when its pose stream started. Now
        // a copy more than kGlideDistance off glides there fast (no pop); only past
        // kTeleportDistance (a respawn, a load) does it still jump.
        constexpr float kGlideDistance = 2.5f;
        constexpr float kTeleportDistance = 15.0f;

        // Move `cur` toward `to` by at most `step` metres; true when it arrived.
        bool StepToward(float* cur, const float* to, float step)
        {
            const float d = Dist3(cur, to);
            if (d <= step || d < 1.0e-4f) { memcpy(cur, to, sizeof(float) * 3); return true; }
            for (int i = 0; i < 3; ++i) cur[i] += (to[i] - cur[i]) * (step / d);
            return false;
        }

        bool IsCombatReplayed(StringId64 npc);   // combat animation streaming (below)

        void PublishGuardedEnemies()
        {
            int i = 0;
            for (auto& [sid, f] : g_followers) {
                if (i >= kMaxGuardedEnemies) break;
                if (!f.aiOff || !f.haveTarget || IsDead(sid)) continue;
                if (sid == g_localGrabNpc || g_clientOwnedLocal.count(sid) != 0) continue;   // never guard client-grabbed or client-owned AI
                if (!coop::ShouldGuardEnemyFollower(IsCombatReplayed(sid), IsDog(sid))) continue;
                const uintptr_t ptr = static_cast<uintptr_t>(DcManager::LookupObject(sid));
                if (!ptr) continue;
                g_guardedEnemyPids[i].store(EnemyProcessId(ptr), std::memory_order_relaxed);
                g_guardedEnemyPtrs[i++].store(ptr, std::memory_order_relaxed);
            }
            if (i < kMaxGuardedEnemies && g_remoteBuddyCopySid && ENTITY::DOES_EXIST(g_remoteBuddyCopySid) && !IsDead(g_remoteBuddyCopySid)) {
                if (const uintptr_t ptr = static_cast<uintptr_t>(DcManager::LookupObject(g_remoteBuddyCopySid))) {
                    g_guardedEnemyPids[i].store(EnemyProcessId(ptr), std::memory_order_relaxed);
                    g_guardedEnemyPtrs[i++].store(ptr, std::memory_order_relaxed);
                }
            }
            const int n = i;
            for (; i < kMaxGuardedEnemies; ++i) {
                g_guardedEnemyPtrs[i].store(0, std::memory_order_relaxed);
                g_guardedEnemyPids[i].store(0, std::memory_order_relaxed);
            }
            g_guardedEnemyCount.store(n, std::memory_order_release);
        }

        // Client. The game's icon "a new wave comes in here" (ss-highlight-new-wave, ASSAULT / CAPTURE, 7 s) takes its place once, from where
        // our copies spawned, and they stand where the host has them a moment later: a door nobody comes through was marked.
        void MoveNewWaveIcon(const float at[3])
        {
            static std::vector<std::pair<float, coop::wavecopy::Place>> s_wave;
            std::erase_if(s_wave, [](const auto& p) { return g_clock - p.first > 3.0f || p.first > g_clock; });
            s_wave.push_back({ g_clock, { at[0], at[1], at[2] } });
            constexpr StringId64 kIcon = SID("ss-highlight-new-wave-1");
            if (!ENTITY::DOES_EXIST(kIcon) || static_cast<StringId64>(DC::Call<"get-script-state">(kIcon)) != SID("active")) return;
            std::vector<coop::wavecopy::Place> all;
            for (const auto& [t, p] : s_wave) all.push_back(p);
            const coop::wavecopy::Place mid = coop::wavecopy::GroupMiddle(all);
            LOCATOR::SET_OBJECT_LOCATOR(0x6313753AABAC32EDull, MEMORY::ALLOC_BOUND_FRAME(Vector3{ mid[0], mid[1], mid[2] }, Quaternion{}));
        }

        void TickFollowers(float dt)
        {
            const bool isHost = net::session::IsHost();
            for (auto it = g_followers.begin(); it != g_followers.end();) {
                const StringId64 npc = it->first;
                Follower& f = it->second;
                const int placedBy = std::exchange(f.placedBy, -1);
                if (isHost && g_clientOwnedHost.count(npc) == 0) { it = g_followers.erase(it); continue; }
                if (!ENTITY::DOES_EXIST(npc) || (!isHost && g_clock - f.lastSeen > kFollowerTimeout)) {
                    // r78a: a silent lease expiry is a role change too (the host takes it back and its "fire out" / "stun over" must land)
                    if (g_clientOwnedLocal.erase(npc) && ENTITY::DOES_EXIST(npc)) StatusRoleChanged(npc);
                    it = g_followers.erase(it);
                    continue;
                }
                if (!isHost && f.hostDeadSince >= 0.0f && g_clock - f.hostDeadSince > kHostDeadHealSec
                    && npc != g_rxAnimNpc && (npc != g_rvNpc || g_clock - g_rvLast > coop::kVictimReleaseSec)   // a quiet death hold dies posed
                    && npc != g_bossDeathNpc && !IsDeadOrZeroHp(npc)) {   // not while our death cinematic has it
                    // H4: the host's 30 Hz stream says dead, its kill event never landed here (expired / dropped)
                    static int s_healLogs = 0;
                    if (++s_healLogs <= 30 || s_healLogs % 100 == 0)
                        TO1_LOG("[desync] heal: host reports %016llX dead for %.1f s, ours alive -> killing it here (#%d)\n",
                            static_cast<unsigned long long>(npc), g_clock - f.hostDeadSince, s_healLogs);
                    g_known[npc] = { 0.0f, true };         // FIRST: never echoed back as our own kill
                    if (!DeferBossDeath(npc)) ApplyDeath(npc);   // the Rat King dies in our own death cinematic
                }
                if (IsDeadOrZeroHp(npc)) {
                    // release pose/guard immediately as soon as hp hits 0 so nothing fights the ragdoll
                    if (const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(npc))) ClearGuardedEnemy(o, EnemyProcessId(o));
                    DropCombatPoseCaches(npc);
                    if (g_clientOwnedLocal.count(npc) != 0) g_ownedDeadLocal.insert(npc);   // its death bomb is still ours to send
                    g_clientOwnedLocal.erase(npc);
                    ++it;
                    continue;
                }
                if (g_clientOwnedLocal.count(npc) != 0) { ++it; continue; }   // native AI active on client
                if (!f.haveTarget) { ++it; continue; }    // waiting on first pose/position from owner
                if (npc == g_rxAnimNpc || npc == g_rvNpc || npc == g_localGrabNpc) { ++it; continue; }   // playing the partner's melee stream / posed / client grab
                if (BossIgcHolds(npc)) { ++it; continue; }     // our own boss cinematic animates it (no locator / move / weapon writes)

                // A checkpoint load (joining, the host restarting) replaces every enemy with a fresh
                // one of the same name, often after we already took the old one over: M3.69 test,
                // the join reload's fresh handlers kept their own AI and their leash (shooting on
                // their own, dog on the rope). A new game object = take it over again.
                {
                    // heap compaction moves the object but keeps its ProcessId -- that is the SAME enemy, so
                    // follow the pointer silently. Only a different ProcessId is a real reload / respawn.
                    const uintptr_t p = static_cast<uintptr_t>(DcManager::LookupObject(npc));
                    const uint32_t pid = p ? EnemyProcessId(p) : 0;
                    const coop::pidtrack::Verdict v = coop::pidtrack::Classify(f.proc, f.pid, p, pid);
                    // (unreadable ids: the old pointer compare, and the lookup can flick between objects: at most once in 2 s)
                    if ((v == coop::pidtrack::Verdict::Replaced || (v == coop::pidtrack::Verdict::Unknown && g_clock - f.lastReplaced > 2.0f)) && f.aiOff) {
                        f.lastReplaced = g_clock;
                        f.aiOff = false;
                        f.leashTries = 0;
                        f.leashNext = 0.0f;
                        f.weaponNext = 0.0f;
                        f.snapped = false;                     // a new object stands wherever it spawned
                        coop::enemyweapon::OnPidVerdict(v, f.givenWeapon);   // a new object (only): give its weapon again
                        static int s_replacedLogs = 0;
                        if (++s_replacedLogs <= 30 || s_replacedLogs % 100 == 0)
                            TO1_LOG("[enemies] %016llX was made anew by the game: taking it over again\n", static_cast<unsigned long long>(npc));
                    }
                    if (p) { f.proc = p; if (pid) f.pid = pid; }
                }
                if (!f.aiOff) { TakeOver(npc, true); f.aiOff = true; }   // perceive (detection meter here)
                // the host's first position for it. Far from there (our copy spawned early at another door) it
                // jumps there once -- never walks or glides across the map -- and a parked copy is shown again.
                if (!f.snapped) {
                    const Transform t0 = LOCATOR::GET_TRANSFORM(npc);
                    const float cur0[3] = { t0.Position.x, t0.Position.y, t0.Position.z };
                    const float err0 = Dist3(cur0, f.targetPos);
                    // still hidden, or born a moment ago: nobody sees the jump. Such a copy used to appear up to 3 m off and was pulled there in
                    // front of us. 0.5 m: one that only sways on its place (chained) is not teleported.
                    const bool unseen = g_unclaimedHidden.count(npc) != 0 || g_clock - f.claimedAt < 0.1f;
                    if (coop::ShouldSnapInitialFollower(f.snapped, err0, unseen ? 0.5f : 3.0f)) {
                        const Vector3 target{ f.targetPos[0], f.targetPos[1], f.targetPos[2] };
                        {
                            net::hooks::PuppetTeleportScope allow;   // ours, never blocked by a guard
                            DC::Call<"npc-teleport-to">(npc, MEMORY::ALLOC_BOUND_FRAME(target, YawQuat(f.targetYaw)));
                        }
                        LOCATOR::SET_OBJECT_LOCATOR(npc, MEMORY::ALLOC_BOUND_FRAME(target, YawQuat(f.targetYaw)));
                        f.lastCmdMode = -1;
                        static int s_snapLogs = 0;
                        if (++s_snapLogs <= 100 || s_snapLogs % 100 == 0) {
                            const Vector3 me = LOCATOR::GET_TRANSFORM(SID("player")).Position;
                            TO1_LOG("[enemies] %016llX appeared %.1f m from where the host has it: moved there, %.1f m from our player\n",
                                static_cast<unsigned long long>(npc), err0, std::hypot(me.x - target.x, me.y - target.y, me.z - target.z));
                        }
                    }
                    f.snapped = true;
                    UnhideUnclaimed(npc, "the host has it now");
                    g_unclaimedDone.insert(npc);
                    if (!isHost) MoveNewWaveIcon(f.targetPos);
                }
                if (f.leashTries >= 0 && f.leashTries < 5 && g_clock >= f.leashNext) {
                    f.leashNext = g_clock + 1.0f;              // retry once a second, 5 times at most
                    DropLeash(npc, f.leashTries);
                }
                // the host enemy's real weapon. npc-give-weapon (exe+63D050) creates, stores
                // and equips it, and fails when the copy already holds that id: so it runs only when
                // npc-get-weapon differs, and the decision is made once per weapon id (no retry loop).
                if (!isHost || g_clientOwnedHost.count(npc) != 0) {   // the host's copy of a client-owned enemy too
                    if (const auto rw = g_rxWeapon.find(npc); rw != g_rxWeapon.end()) f.hostWeapon = rw->second;
                    if (coop::enemyweapon::GiveDue(f.hostWeapon, f.givenWeapon)) {
                        const uint64_t before = WeaponOf(npc);
                        if (coop::enemyweapon::DecideGive(f.hostWeapon, f.givenWeapon, before)) {
                            DC::Call<"npc-set-primary-weapon">(npc, f.hostWeapon, 1ull);   // one it carries: a give destroys the one in hand
                            if (WeaponOf(npc) != f.hostWeapon) DC::Call<"npc-give-weapon">(npc, f.hostWeapon, 999ull, 1ull);
                            f.weaponNext = 0.0f;
                        }
                    }
                    // in its hand or put away, as its owner has it. Its AI is off: npc-weapon-up (a gesture) never drew a gun or a bow (archers in
                    // the logs went on without one, up to 4.4 s), and npc-request-melee-weapon takes out a carried blade instead of the gun.
                    // npc-holster-weapon (exe+63DC40) mode 4 sets it at once. Dogs / infected have nothing to draw; a melee with us is the engine's.
                    if (g_clock >= f.weaponNext) {
                        f.weaponNext = g_clock + 0.1f;
                        if (WeaponInHand(npc) != f.hostArmed && WeaponOf(npc) && !IsDog(npc) && f.proc && !IsOfClass(f.proc, kRvaInfectedClassId)
                            && DC::Call<"npc-in-melee-with-player?">(npc) != 1) {
                            DC::Call<"npc-holster-weapon">(npc, 4ull, f.hostArmed ? 0ull : 1ull, 0.0f, 0ull);
                            if (f.hostArmed) DC::Call<"npc-set-weapon-visible">(npc, 1ull);
                            const bool took = WeaponInHand(npc) == f.hostArmed;
                            if (!took) f.weaponNext = g_clock + 1.0f;
                            static int s_drawLogs = 0;
                            if (++s_drawLogs <= 60) TO1_LOG("[enemies] %016llX: its weapon is %s on the other PC, the same here: %s\n",
                                static_cast<unsigned long long>(npc), f.hostArmed ? "in its hand" : "put away", took ? "yes" : "NO");
                        }
                    }
                }
                if (IsCombatReplayed(npc) || IsDog(npc)) {
                    // its animation comes from the host: place it straight at the host enemy's
                    // position / facing (smoothed between the 30 Hz updates), no path steering
                    const Transform t = LOCATOR::GET_TRANSFORM(npc);
                    const float a = (std::min)(1.0f, (dt > 0.0f ? dt : 1.0f / 60.0f) * 22.0f);   // was 12 (yaw only since an earlier build)
                    float cur[3] = { t.Position.x, t.Position.y, t.Position.z };
                    float goal[3];                                 // steady playback between the 30 Hz positions
                    FollowGoal(f, goal);
                    const float off = Dist3(cur, goal);
                    if (off > coop::kCombatSnapDist) {          // was 15 m (glided through walls)
                        memcpy(cur, goal, sizeof cur);
                        static int s_combatSnapLogs = 0;           // every visible pop is logged (had none)
                        if (++s_combatSnapLogs <= 30 || s_combatSnapLogs % 100 == 0)
                            TO1_LOG("[enemies] %016llX was %.1f m off: moved to its place at once (%d so far)\n", static_cast<unsigned long long>(npc), off, s_combatSnapLogs);
                    }
                    // on its place. What it was off when this source of places began (its AI ran here until now, or it walked there on its own) goes
                    // along with it and fades in 0.4 to 1 s, 12 m/s at most. Going straight there at 12 m/s pulled a running enemy 0.2 m (ping 20 ms) to
                    // 0.7 m (100 ms) backwards in a few frames at every hand-over; 0.4 s for 0.7 m still nearly stopped a run of 3 to 4 m/s.
                    // A place that leaps (2x its speed / 12 m/s: packets after a pause) is a new start too, after one step of that size.
                    else {
                        const float step = (std::max)(f.hostSpeed * 2.0f, 12.0f) * (dt > 0.0f ? dt : 1.0f / 60.0f);
                        f.placedBy = f.pairU >= 0.0f;
                        const bool leapt = f.placedBy == placedBy && Dist3(goal, f.place) > step;
                        if (leapt) StepToward(cur, goal, step);
                        if (leapt || f.placedBy != placedBy) {
                            for (int i = 0; i < 3; ++i) f.gap[i] = cur[i] - goal[i];
                            f.gapAt = g_clock;
                            f.gapSecs = (std::max)(std::clamp(off * 1.2f, 0.4f, 1.0f), off / 8.0f);
                        }
                        memcpy(f.place, goal, sizeof goal);
                        const float u = (std::min)((g_clock - f.gapAt) / f.gapSecs, 1.0f), left = 1.0f - u * u * (3.0f - 2.0f * u);
                        for (int i = 0; i < 3; ++i) cur[i] = goal[i] + f.gap[i] * left;
                    }
                    const float goalYaw = f.pairU >= 0.0f ? f.fromYaw + WrapAngle(f.targetYaw - f.fromYaw) * f.pairU : f.targetYaw;
                    const float turn = WrapAngle(goalYaw - YawOf(t.Rotation));
                    const float yaw = YawOf(t.Rotation) + turn * (f.pairU >= 0.0f && std::fabs(turn) < 0.35f ? 1.0f : a);   // eased only onto a new stream
                    LOCATOR::SET_OBJECT_LOCATOR(npc, MEMORY::ALLOC_BOUND_FRAME(Vector3{ cur[0], cur[1], cur[2] }, YawQuat(yaw)));
                    f.lastCmdMode = -1;
                    ++it;
                    continue;
                }
                const Transform t = LOCATOR::GET_TRANSFORM(npc);
                const float cur[3] = { t.Position.x, t.Position.y, t.Position.z };
                const float err = Dist3(cur, f.targetPos);
                const Vector3 target{ f.targetPos[0], f.targetPos[1], f.targetPos[2] };

                if (err > kTeleportDistance) {
                    net::hooks::PuppetTeleportScope allow;       // ours, never blocked by a guard
                    DC::Call<"npc-teleport-to">(npc, MEMORY::ALLOC_BOUND_FRAME(target, YawQuat(f.targetYaw)));
                    f.lastCmdMode = -1;
                    static int s_teleportLogs = 0;
                    if (++s_teleportLogs <= 30 || s_teleportLogs % 100 == 0)
                        TO1_LOG("[enemies] %016llX was %.1f m off: teleported to its place (%d so far)\n", static_cast<unsigned long long>(npc), err, s_teleportLogs);
                }
                // no SET_OBJECT_LOCATOR glide here: this enemy is not guarded, so UpdateRootLocator put it
                // straight back (running in place). npc-move-to drives everything inside kTeleportDistance,
                // sprinting (mode 2) while it is more than kGlideDistance behind.
                else if (err > kGlideDistance || f.hostSpeed > 0.4f || err > 1.0f) {
                    const float speed = (std::max)(f.hostSpeed, err * 0.8f);
                    const int mode = err > kGlideDistance ? 2 : (speed < 1.8f ? 0 : (speed < 4.2f ? 1 : 2));
                    if (mode != f.lastCmdMode || Dist3(f.targetPos, f.lastCmdGoal) > 0.75f || g_clock - f.lastCmdAt > 1.5f) {
                        DC::Call<"npc-move-to">(npc, MEMORY::ALLOC_BOUND_FRAME(target, YawQuat(f.targetYaw)),
                            static_cast<uint64_t>(mode), 0ull, 0ull, 0ull, 0ull, 0ull);
                        memcpy(f.lastCmdGoal, f.targetPos, sizeof(f.lastCmdGoal));
                        f.lastCmdMode = mode;
                        f.lastCmdAt = g_clock;
                    }
                }
                else if (std::fabs(WrapAngle(f.targetYaw - YawOf(t.Rotation))) > 0.20f && g_clock - f.lastTurnAt > 0.15f) {   // was 0.45 rad / 0.5 s
                    // standing: turn to the host's facing (in place, so it aims the same way)
                    LOCATOR::SET_OBJECT_LOCATOR(npc, MEMORY::ALLOC_BOUND_FRAME(t.Position, YawQuat(f.targetYaw)));
                    f.lastTurnAt = g_clock;
                    f.lastCmdMode = -1;
                }
                ++it;
            }
            PublishFollowerPtrs();
            PublishGuardedEnemies();
        }

        // ------------------------------------------------------------------ enemy gunshots
        // Host: hk_Shot sees every weapon fire; one fired by an enemy is turned into an
        // NEVT_COOP_ENEMY_FIRE for the partner, whose copy fires its weapon (npc-fire-weapon).
        // The shot hook runs off our tick, so it only drops the shooter's process id into a
        // small ring; the tick maps ids to enemy names (refreshed with the position packets).
        constexpr int kShotRing = 32;
        struct EnemyShot { uint32_t generation, id; };
        std::atomic<uint32_t> g_shotGeneration{1};
        coop::audio::VoxQueue<kShotRing, EnemyShot> g_shots;
        void DiscardEnemyShots() {
            g_shotGeneration.fetch_add(1, std::memory_order_acq_rel);
            g_shots.Discard();
        }
        std::vector<std::pair<uint32_t, StringId64>> g_enemyIds;   // host: process id -> enemy name
        std::mutex g_enemyIdsLock;           // publication vs EnemyByProcessId (damage hook)
        // an AI hand-off refreshes the ids on the next tick, not up to 0.5 s later. Before, a reclaimed enemy's real shots
        // in that window were "unmapped" and never sent, and a hit on the partner's copy by a just-taken enemy went out with attacker
        // 0 (client 18:32:59.650, 220 ms after "client took AI of 0EEBE9376EF2A51C").
        bool g_enemyIdsStale = false;

    }

    // ---------------------------------------------------------------------- late-join reconcile
    // The host's living enemies (CoopAlive, every 2 s). Once the partner stands next to the host
    // (coop::IsPlacedWithHost), its enemy set is made to match: an enemy alive here but not on the
    // host is removed; an enemy alive on the host but missing here is spawned from the spawner of
    // the same name (normal spawn, so the entity gets that same name and syncs like the others).
    namespace {
        struct AliveSnap {
            bool have = false;
            float at = 0.0f;
            std::unordered_map<StringId64, std::array<float, 3>> enemies;
            std::unordered_set<StringId64> dead;           // No Return: dead there this round
        } g_alive;
        std::unordered_map<StringId64, int> g_spawnTries;  // missing enemies we tried to spawn
        // Enemies alive here but not in the host's snapshot, and since when (g_clock). M3.61 logs:
        // the guest removed enemies the host's list briefly lacked and spawned them back 8-12 s
        // later -- they vanished and popped in elsewhere. Now they must be missing from the
        // host's list for kRemoveAfter (two snapshots at least) before they are removed.
        std::unordered_map<StringId64, float> g_missingSince;
        constexpr float kRemoveAfter = 3.5f;
        // No Return wave SIDs are not the campaign's stable names. Killing a guest enemy the
        // host's list lacks would wipe the wave. Logged once per SID until Reset.
        std::unordered_set<StringId64> g_nrMismatchLogged;
        std::unordered_set<StringId64> g_nrSidLogged;
        float g_sidLogNext = 0.0f;                         // LogNoReturnEnemySids runs at 1 Hz
        float g_nextReconcile = 0.0f;
        constexpr int kMaxSpawnsPerRound = 4;
        constexpr int kMaxSpawnsPerFight = 64;             // far more than a fight has; a host could name every spawner of the level
        constexpr int kMaxSpawnTries = 3;

        // One line when the living enemies of the two PCs differ for 6 s, one when they agree again. Called every 2 s.
        int g_waveDiffLooks = 0;
        void LogWaveSync()
        {
            if (!coop::InNoReturn() || coop::InNoReturnHub()) return;
            size_t matched = 0, clientOnly = 0;
            for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDead(npc)) continue;
                if (g_alive.enemies.count(npc)) ++matched; else ++clientOnly;
            }
            const size_t host = g_alive.enemies.size(), missing = host > matched ? host - matched : 0;
            if (!missing && !clientOnly) {
                if (g_waveDiffLooks >= 3) TO1_LOG("[enemies] both PCs have the same %zu living enemies again\n", host);
                g_waveDiffLooks = 0;
            }
            else if (++g_waveDiffLooks == 3)
                TO1_LOG("[enemies] DIFFERENT for 6 s: the host has %zu living enemies, %zu of them are not here, %zu live only here\n", host, missing, clientOnly);
        }

        // a host enemy that is alive there and missing here, and has no spawner of its own
        // here (a wave copy "<spawner>-<n>"). It is NOT spawned: the copy index comes from this
        // PC's own per-spawner counter (exe+936E680, bumped in exe+1BC5290), so a spawn here would
        // get "<spawner>-<our next index>", not the host's name, and shift every later copy of that
        // spawner (see the report, Section 2). Logged once per enemy per epoch.
        std::unordered_set<StringId64> g_waveMissingLogged;
        uint32_t g_waveMissingEpoch = 0;
        void LogMissingWaveCopy(StringId64 npc, const std::array<float, 3>& pos)
        {
            if (g_waveMissingEpoch != g_encEpoch) { g_waveMissingEpoch = g_encEpoch; g_waveMissingLogged.clear(); }
            if (g_waveMissingLogged.size() >= 64 || !g_waveMissingLogged.insert(npc).second) return;
            TO1_LOG("[enemies] the host's %016llX (at %.1f %.1f %.1f) is not here yet\n", static_cast<unsigned long long>(npc), pos[0], pos[1], pos[2]);
        }

        // client, No Return encounter, 20 Hz (was 10): park the enemies the host has not reported (see HiddenUnclaimed), and
        // release dead ones and fail open after 12 s only when host snapshots are stale.
        void TickUnclaimedEnemies(float dt)
        {
            static float s_acc = 0.0f;
            s_acc += dt;
            if (s_acc < 0.05f) return;
            s_acc = 0.0f;
            if (!coop::InNoReturn() || coop::InNoReturnHub() || net::session::IsHost()) {
                if (!g_unclaimedHidden.empty()) UnhideAllUnclaimed("left the encounter");
                return;
            }
            // the host reports it alive / we follow it -> not (or no longer) a host kill
            for (auto it = g_partnerPreKilled.begin(); it != g_partnerPreKilled.end(); )
                // a roll call (one per 2 s) older than the kill still lists it and dropped every queued kill within 50 ms
                it = (g_followers.count(it->first) || (g_alive.enemies.count(it->first) && g_alive.at > it->second + 1.0f))
                    ? g_partnerPreKilled.erase(it) : std::next(it);
            const bool fresh = coop::HostRosterFresh(g_encEpoch, g_alive.have, g_clock, g_alive.at);
            StringId64 due[16];
            bool dueKill[16] = {};
            int nDue = 0;
            for (const auto& [npc, h] : g_unclaimedHidden) {
                if (nDue >= 16) break;
                const bool exists = ENTITY::DOES_EXIST(npc) && !IsDead(npc);
                if (exists && BossIgcHolds(npc)) { due[nDue++] = npc; continue; }
                if (exists && coop::ShouldKillPreKilledEnemy(g_partnerPreKilled.count(npc) > 0, g_alive.enemies.count(npc) > 0, g_followers.count(npc) > 0)) {
                    dueKill[nDue] = true;
                    due[nDue++] = npc;
                }
                else if (!exists || coop::UnclaimedHideTimedOut(g_clock, h.hiddenAt, 12.0f, fresh))
                    due[nDue++] = npc;
            }
            for (int i = 0; i < nDue; ++i) {
                if (dueKill[i]) { KillPreKilled(due[i], "while parked"); continue; }
                const auto npc = due[i];
                const auto obj = static_cast<uintptr_t>(DcManager::LookupObject(npc));
                const auto parked = g_unclaimedHidden.find(npc);
                if (parked == g_unclaimedHidden.end()) continue;
                const auto pid = parked->second.pid;
                if (obj && (!pid || pid == EnemyProcessId(obj)) && ENTITY::DOES_EXIST(npc) && !IsDead(npc)
                    && !g_followers.count(npc) && g_inert.count(npc)) ReleaseTakeOver(npc, 0ull);
                UnhideUnclaimed(npc, !ENTITY::DOES_EXIST(npc) ? "gone" : IsDead(npc) ? "it died" :
                    BossIgcHolds(npc) ? "a boss scene plays" : "the host never had it");
            }
            if (g_alive.enemies.size() >= static_cast<size_t>(kMaxCoopAlive)) return;   // capped list: an unlisted enemy may be the host's
            for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDead(npc)) continue;
                if (npc == g_rxAnimNpc || npc == g_rvNpc || BossIgcHolds(npc)) continue;
                if (g_followers.count(npc) || g_alive.enemies.count(npc) || g_unclaimedHidden.count(npc) || g_unclaimedDone.count(npc)) continue;
                const uintptr_t obj = static_cast<uintptr_t>(DcManager::LookupObject(npc));
                if (!obj) continue;
                if (coop::ShouldKillPreKilledEnemy(g_partnerPreKilled.count(npc) > 0, false, false)) {   // the host killed it already
                    KillPreKilled(npc, "on spawn");
                    continue;
                }
                TakeOver(npc);                      // frozen where it spawned: it never runs out of the wrong door
                HiddenUnclaimed h;
                h.hiddenAt = g_clock;
                h.pid = EnemyProcessId(obj);
                const bool hid = NetSetAllMeshesVisible(obj, false, &h.shownBits);
                g_unclaimedHidden[npc] = h;
                if (!hid) TO1_LOG("[enemies] WARNING: %016llX is not on the host yet and could not be hidden\n", static_cast<unsigned long long>(npc));
            }
        }

        // ss-t2r-flo-arcade-bloater-fight-reinforcements, lambda 1178
        // tests this countdown before it can enter spawn. Renew a short hold
        // only while Reconcile has a current host. On loss it expires natively.
        constexpr StringId64 kArcadeRf = 0x2B02AB2295C705BBull;
        constexpr StringId64 kArcadeTimer = 0x6886ABEE02A330A7ull;
        constexpr StringId64 kArcadeWait = 0x9DA02CD2B242C6F0ull;
        void TickArcadeClient()
        {
            static float next = 0.0f;   // also after the boss died: his script still waited at wave 0 here and made its own four
            if (next > g_clock && next - g_clock <= 0.2f) return;
            next = g_clock + 0.2f;
            const bool fresh = coop::HostRosterFresh(g_encEpoch, g_alive.have, g_clock, g_alive.at);
            const bool placed = coop::IsPlacedWithHost();
            if (!fresh || !placed || !ENTITY::DOES_EXIST(kArcadeRf)) return;
            const bool waiting = DC::Call<"get-script-state">(kArcadeRf) == kArcadeWait;
            if (!waiting) return;
            const uint64_t raw = DC::Call<"get-float">(kArcadeTimer, kArcadeRf);
            if (raw != ~0ull && coop::HoldArcadeTimer(fresh, placed, waiting, floatFromUint64(raw)))
                DC::Call<"set-float">(kArcadeTimer, 1.0f, kArcadeRf);
        }

        void Reconcile()
        {
            if (!g_alive.have || g_clock - g_alive.at > 5.0f) return;   // stale snapshot
            LogWaveSync();
            int spawned = 0;

            // 1) alive here, not on the host -> remove (quietly: the host killed it or never had it).
            //    A full snapshot (the cap was hit) may be missing enemies the host does have, so
            //    nothing is removed then.
            const bool complete = g_alive.enemies.size() < static_cast<size_t>(kMaxCoopAlive);
            for (StringId64 npc : complete ? FEDRA::GET_ALL_ENEMIES() : std::vector<StringId64>{}) {
                if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDead(npc)) continue;
                if (g_alive.enemies.count(npc)) { g_missingSince.erase(npc); continue; }
                if (npc == g_rxAnimNpc || npc == g_rvNpc || npc == g_bossDeathNpc) continue;   // mid-execution: the host's kill report follows its stream (or our death cinematic kills it)
                auto ms = g_missingSince.try_emplace(npc, g_alive.at).first;
                if (g_alive.at - ms->second < kRemoveAfter) continue; // not missing long enough yet
                g_missingSince.erase(ms);
                if (coop::InNoReturn()) {
                    if (coop::ShouldKillPreKilledEnemy(g_partnerPreKilled.count(npc) > 0, false, g_followers.count(npc) > 0)
                        || (g_alive.dead.count(npc) && g_unclaimedHidden.count(npc))) {   // its kill never landed here
                        KillPreKilled(npc, "reconcile");
                        continue;
                    }
                    if ((g_hostClaimed.count(npc) || g_alive.dead.count(npc)) && !g_followers.count(npc)) {   // dead
                        // H4: the host streamed it this epoch; now it is neither streamed nor alive there -> dead / gone on
                        // the host and its kill never landed here. (Never-claimed early spawns stay parked as before.)
                        TO1_LOG("[enemies] DIFFERENT: %016llX is dead on the host but alive here - killed here\n", static_cast<unsigned long long>(npc));
                        g_known[npc] = { 0.0f, true };
                        if (!DeferBossDeath(npc)) ApplyDeath(npc);   // the Rat King dies in our own death cinematic
                        continue;
                    }
                    if (g_nrMismatchLogged.insert(npc).second)
                        TO1_LOG("[enemies] DIFFERENT: %016llX is not on the host, it stays here%s\n", static_cast<unsigned long long>(npc),
                            g_unclaimedHidden.count(npc) ? ", INVISIBLE" : "");
                    continue;
                }
                ENTITY::KILL_ENTITY(npc);
                g_known[npc] = { 0.0f, true };            // not reported back as our own kill
                g_followers.erase(npc);
                TO1_LOG("[enemies] DIFFERENT: %016llX is not on the host - removed here\n", static_cast<unsigned long long>(npc));
            }

            // 2) alive on the host, missing here -> spawn from the same-named spawner
            const bool nr = coop::InNoReturn() && !coop::InNoReturnHub();
            std::erase_if(g_deadHereSince, [](const auto& d) { return !g_alive.enemies.count(d.first); });
            for (auto& [npc, pos] : g_alive.enemies) {
                if (spawned >= kMaxSpawnsPerRound || g_spawnTries[0] >= kMaxSpawnsPerFight) break;   // [0] = all of this fight (no enemy is 0)
                const bool exists = ENTITY::DOES_EXIST(npc);
                const auto known = g_known.find(npc);
                // our kill never reached the host (its event expired after 30 s, or went down with the session): report it again.
                // 8 s: a kill in order leaves the list within ~6 s (death stream <= 4 s, a list every 2 s).
                if (nr && npc != kBossRk && (exists ? IsDead(npc) : (known != g_known.end() ? known->second.dead : StoodHere(npc)))) {
                    const auto since = g_deadHereSince.try_emplace(npc, g_alive.at).first;
                    if (KillReportHeld(npc) || g_alive.at - since->second < 8.0f) continue;
                    since->second = g_alive.at;
                    g_known[npc].dead = false;
                    SendKillNow(npc, "the host still had it alive");
                    continue;
                }
                if (exists) continue;
                int& tries = g_spawnTries[npc];
                if (tries >= kMaxSpawnTries) continue;
                ++tries;
                // The game spawns a numbered copy from the *base* and tracks the
                // returned SID. The copy itself has no same-named spawner.
                if (const auto base = coop::ArcadeReinforcementBase(npc); base && nr && ENTITY::DOES_EXIST(kArcadeRf)) {
                    if (!DC::Call<"get-spawner", Spawner>(base)) continue;
                    const StringId64 got = DC::Call<"spawn-entity">(base, 0ull, 0ull);
                    TO1_LOG("[enemies] the host's reinforcement %016llX is made here as %016llX (try %d)\n",
                        static_cast<unsigned long long>(npc), static_cast<unsigned long long>(got), tries);
                    if (!got || got == ~0ull) continue;
                    ++spawned;
                    if (coop::ArcadeReinforcementBase(got) != base || !ENTITY::DOES_EXIST(got)) continue;
                    // Never bind an earlier ordinal to the wrong host enemy.
                    // Normal unclaimed parking covers gaps in the host list.
                    DC::Call<"npc-set-force-drop-table">(got, 0x7AD56270AEAC1C9Cull);
                    DC::Call<"npc-set-zone-region">(got, 0xFD96C0346C6F2FD8ull);
                    const auto box = MEMORY::NEW_BOXED_VALUE(BoxedValueType::kSymbol, got);
                    if (box && box != ~0ull) DC::Call<"darray-append">(0xA66489A78DAB187Bull, box, 1ull);
                    continue;
                }
                if (!DC::Call<"get-spawner", Spawner>(npc)) {         // not in this machine's loaded levels
                    if (nr) LogMissingWaveCopy(npc, pos);              // a wave copy -> logged, never spawned
                    continue;
                }
                const StringId64 got = ENTITY::SPAWN_ENTITY(npc, Vector3{ pos[0], pos[1], pos[2] }, Quaternion{}, 0);
                TO1_LOG("[enemies] DIFFERENT: %016llX was missing here - made at %.1f %.1f %.1f%s\n", static_cast<unsigned long long>(npc), pos[0], pos[1], pos[2], got ? "" : " - FAILED");
                if (got) { ++spawned; ++g_spawnTries[0]; }
            }
        }

        // One line per enemy SID in a No Return encounter (not the hideout), so the first
        // two-PC run can show whether a wave's names match on both machines.
        void LogNoReturnEnemySids()
        {
            if (!coop::InNoReturn() || coop::InNoReturnHub()) return;
            if (g_clock < g_sidLogNext) return;               // GET_ALL_ENEMIES is a DC call
            g_sidLogNext = g_clock + 1.0f;
            for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                if (!npc || g_nrSidLogged.count(npc)) continue;  // logged ones skip the DC checks
                if (IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDead(npc)) continue;
                g_nrSidLogged.insert(npc);
                const Transform t = LOCATOR::GET_TRANSFORM(npc);
                const uintptr_t lookObj = static_cast<uintptr_t>(DcManager::LookupObject(npc));
                char spawner[65] = {};
                if (lookObj) ReadSpawnerName(Rd<uintptr_t>(lookObj + 0x150), spawner);
                TO1_LOG("[enemies] %016llX appeared at %.1f %.1f %.1f %s\n", static_cast<unsigned long long>(npc), t.Position.x, t.Position.y, t.Position.z, spawner);
                if (const uintptr_t obj = lookObj) {
                    if (NetLearnEnemyRig(obj)) { g_crRigMismatch.clear(); ++g_rigLearnGen; }   // gen (a new variant -> retry the rejected)
                }
            }
        }

        // HOLDOUT (card mode 2) runs as DC state script ss-prep-defense-manager on process
        // 'ss-defense-manager-1 (all 5 defense level-script paks). Per PC it counts kills (++ on every local
        // 'npc-died), shows total - kills on the HUD, spawns while alive < active-target && spawned < total
        // (targets switch per PC on the buddy-priority events) and wins on kills >= total && alive == 0.
        // 2-PC: the client spawned 11 s early / 15 s late and finished 79 s after the host. Now the host
        // sends its ints; the client writes total + kills into its own manager and spawns only while the host
        // has spawned more (the seeded composition gives both PCs the same "<spawner>-<n>" names).
        constexpr StringId64 kHoMgr      = 0xFA084D38FE77092Aull;   // ss-defense-manager-1
        constexpr StringId64 kHoWaveNpcs = 0x88F409F4BF0F056Aull;   // wave npcs spawned this encounter (group process)
        constexpr StringId64 kHoTotal    = 0xC75D966632533F17ull;   // kill quota (intensity 15..40, difficulty -2/-3)
        constexpr StringId64 kHoKills    = 0x76853ADC01E9E854ull;
        constexpr StringId64 kHoAlive    = 0xA7085959458F9F4Aull;   // defense-enemies-alive
        constexpr StringId64 kHoActive   = 0xF97FF8674826F041ull;   // defense-wave-active?
        constexpr StringId64 kHoTarget   = 0x666A36D5D105DD03ull;   // defense-enemies-active-target, copied from the two below each loop
        constexpr StringId64 kHoTgtA     = 0x4734285FD89016B2ull;   // default 7 (buddy-priority modes)
        constexpr StringId64 kHoTgtB     = 0x9659C5907BABFB47ull;   // default 4 (normal priority)
        constexpr StringId64 kHoForceWin = 0xF895736FAB7F0A27ull;   // --all-- event: go('defense-complete-success) unless game over
        constexpr StringId64 kHoBuddyDead = 0x21BA73E8E1FA7A6Cull;  // set at the defend-buddy's HP <= 0 ("*******Buddy Death"); ss-game-over then goes 'game-over
        constexpr StringId64 kHoBuddyHp  = 0x9F2164611C211F24ull;   // defend-buddy HP (default 100) = the shared pool on the host
        constexpr StringId64 kHoDmgStep  = 0xE08F5176DD52B65Bull;   // HP per counted hit (6..13 by difficulty, lambda 4428)
        constexpr StringId64 kHoBuddyVar = 0x43FEF6458EB0E749ull;   // symbol = the defended buddy's name (lambda AD50 compares it)
        constexpr StringId64 kHoHud      = 0xE940A21FB004C4B7ull;   // the bar widget (rogue-ui lambda 6248FA0E1844A136 returns it)
        constexpr StringId64 kHoHudEvt   = 0x3FC397327DF1461Cull;   // its redraw event (float hp / 100, bool hp < 20)
        constexpr int        kHoNoHp     = -32768;

        CoopHoldoutEvent g_hoTx{};          // host: last sent
        float g_hoTxNext = 0.0f, g_hoTxAt = -100.0f;
        CoopHoldoutEvent g_hoRx{};          // client: last from the host
        float g_hoRxAt = -100.0f, g_hoDoneAt = -1.0f;
        bool  g_hoForced = false;
        coop::wavecopy::HoldoutGateState g_hoGate{};
        // HOLDOUT shared buddy pool (see HoObserve)
        int      g_hoLastHp = kHoNoHp;                     // our buddy HP as we last read / wrote it
        uint16_t g_hoOwnDmg = 0, g_hoOwnDmgSent = 0;       // HP our own manager took off this encounter (client: sent to the host)
        float    g_hoOwnDmgAt = -100.0f;
        uint16_t g_hoPeerDmg = 0;                          // host: the client's total applied so far (= the ack it gets back)
        int      g_hoPeerPending = 0;                      // host: received, not applied yet
        int      g_hoRelayN = 0;                           // relayed copy hits on our defended buddy waiting for the count check
        uint16_t g_hoRelayBase = 0;
        float    g_hoRelayAt = -1.0f;

        // Only with the manager present: get-int32 / set-int32 (and LookupObject) report a script error for a
        // missing process; entity-exists? answers quietly. Only holdout levels have this process.
        bool HoldoutHere()
        {
            return coop::InNoReturn() && !coop::InNoReturnHub() && g_encEpoch && ENTITY::DOES_EXIST(kHoMgr);
        }
        int  HoGet(StringId64 var) { return static_cast<int32_t>(DC::Call<"get-int32">(var, kHoMgr)); }   // missing native = -1
        void HoSet(StringId64 var, int v) { DC::Call<"set-int32">(var, v, kHoMgr); }
        void RestoreHoldoutGate()
        {
            if (!g_hoGate.Saved() || !HoldoutHere()) return;
            HoSet(kHoTgtA, g_hoGate.a); HoSet(kHoTgtB, g_hoGate.b); HoSet(kHoTarget, g_hoGate.b);
            TO1_LOG("[holdout] client: restored native targets %d/%d (encounter %u)\n", g_hoGate.a, g_hoGate.b, g_encEpoch);
            g_hoGate = {};
        }

        // HOLDOUT, ONE shared buddy HP pool. The host's 9F21 is the pool. Each PC counts what its
        // own manager took off its own defended buddy (lambdas AD50 'npc-attacked / B850 'melee-attack-hit / BA08 contact drain); the
        // client sends its running total, the host takes off what is new and sends pool + ack in CoopHoldoutEvent, and the client
        // shows pool - (own total - ack). Both bars are redrawn as the script's lambda 58A40BBABC2C0EED does it (set-int32 alone
        // does not move the bar): send-event 3FC397327DF1461C to widget E940A21FB004C4B7 with (hp / 100 float, hp < 20 bool).
        void HoRedraw(int hp)
        {
            const uint64_t ex = DC::Call<"gui2-widget-exists?">(kHoHud);
            if (ex == ~0ull || !(ex & 1)) return;
            DC::Call<"send-event">(kHoHudEvt, kHoHud, DC::Call<"new-boxed-value">(6ull, static_cast<float>(hp) / 100.0f),
                DC::Call<"new-boxed-value">(1ull, hp < 20 ? 1ull : 0ull));
        }
        void HoWrite(int hp) { HoSet(kHoBuddyHp, hp); HoRedraw(hp); g_hoLastHp = hp; }
        bool HoActive()
        {
            const uint64_t a = DC::Call<"get-boolean">(kHoActive, kHoMgr);
            return a != ~0ull && (a & 1) != 0;
        }
        void HoObserve()                                   // what our own manager took off since our last read / write
        {
            const int hp = HoGet(kHoBuddyHp);
            if (hp < 0 || hp > 100) return;
            if (g_hoLastHp != kHoNoHp && hp < g_hoLastHp) g_hoOwnDmg = static_cast<uint16_t>(g_hoOwnDmg + (g_hoLastHp - hp));
            g_hoLastHp = hp;
        }
        void HoBuddyDie(const char* why)                   // the script's own death (lambda B850, last branch): flag, empty bar, npc-die
        {
            const uint64_t b = DC::Call<"get-symbol">(kHoBuddyVar, kHoMgr);
            DC::Call<"set-boolean">(kHoBuddyDead, 1ull, kHoMgr);
            HoWrite(0);
            if (b && b != ~0ull && ENTITY::DOES_EXIST(static_cast<StringId64>(b))) DC::Call<"npc-die">(b, 0ull, 0ull, 1ull, 1ull);
            TO1_LOG("[holdout-pool] shared buddy HP empty (%s) -> our defended buddy %016llX killed (encounter %u)\n", why,
                static_cast<unsigned long long>(b), g_encEpoch);
        }
        // Both managers can have survived their own hit while the combined pool is empty.
        bool HoDeduct(int damage, const char* why)
        {
            if (damage <= 0 || !HoActive() || HoldoutBuddyDead()) return false;
            const int hp = HoGet(kHoBuddyHp);
            if (hp < 0 || hp > 100) return false;
            const int left = coop::wavecopy::HoldoutDeduct(hp, damage);
            if (!left) HoBuddyDie(why);
            else HoWrite(left);
            return true;
        }
        // A hit relayed from the partner's copy landed on our defended buddy (OnBuddyHurt). Our manager counts an 'npc-attacked only
        // when the attacker passes script predicate D97A5B5092EC6460 (unresolved), so if it has not counted it 0.35 s later the
        // script's step is taken off by hand, with the script's own death rule (hp <= step -> dead).
        void HoNoteRelayHit()
        {
            HoObserve();
            if (!g_hoRelayN) g_hoRelayBase = g_hoOwnDmg;
            ++g_hoRelayN;
            g_hoRelayAt = g_clock;
        }
        void HoRelayFallback()
        {
            if (!g_hoRelayN || g_clock - g_hoRelayAt < 0.35f) return;
            const int step = (std::max)(1, HoGet(kHoDmgStep));
            const int need = g_hoRelayN * step, got = static_cast<uint16_t>(g_hoOwnDmg - g_hoRelayBase);
            if (got >= need) { g_hoRelayN = 0; return; }
            if (!HoDeduct(need - got, "partner-side hit on its copy")) return;
            g_hoRelayN = 0;
            g_hoOwnDmg = static_cast<uint16_t>(g_hoOwnDmg + (need - got));
            TO1_LOG("[holdout-pool] relayed copy hit not counted by our manager -> %d taken off by hand, HP %d (encounter %u)\n",
                need - got, g_hoLastHp, g_encEpoch);
        }

        void TickHoldoutHost()
        {
            if (g_clock < g_hoTxNext) return;
            g_hoTxNext = g_clock + 0.25f;
            if (!HoldoutHere()) return;
            const bool active = HoActive();
            if (active && !HoldoutBuddyDead()) {
                HoObserve();
                HoRelayFallback();
                if (g_hoPeerPending > 0 && HoDeduct(g_hoPeerPending, "combined partner damage")) {
                    TO1_LOG("[holdout-pool] host: partner's buddy took %d -> shared HP %d (encounter %u)\n", g_hoPeerPending, g_hoLastHp, g_encEpoch);
                    g_hoPeerPending = 0;
                }
            }
            CoopHoldoutEvent e{};
            e.encEpoch = g_encEpoch;
            e.total   = static_cast<int16_t>(HoGet(kHoTotal));
            e.kills   = static_cast<int16_t>(HoGet(kHoKills));
            e.alive   = static_cast<int16_t>(HoGet(kHoAlive));
            e.spawned = static_cast<int16_t>(active ? static_cast<int32_t>(DC::Call<"darray-count">(kHoWaveNpcs)) : 0);
            e.flags   = static_cast<uint8_t>((active && e.total > 0 && e.kills >= e.total && e.alive == 0 && !HoldoutBuddyDead() ? 1 : 0) | (active ? 2 : 0));
            e.buddyHp  = static_cast<int16_t>(HoGet(kHoBuddyHp));
            if (!active || e.buddyHp < 0 || e.buddyHp > 100) e.buddyHp = kHoNoHp;
            e.buddyAck = static_cast<uint16_t>(g_hoPeerDmg - g_hoPeerPending);
            e.revision = g_hoTx.revision;
            const bool changed = std::memcmp(&e, &g_hoTx, sizeof(e)) != 0;
            if (!changed && g_clock - g_hoTxAt < 1.0f) return;
            const bool logIt = changed && (e.total != g_hoTx.total || e.kills != g_hoTx.kills || e.spawned != g_hoTx.spawned || e.flags != g_hoTx.flags);
            ++e.revision;
            g_hoTx = e;
            g_hoTxAt = g_clock;
            net::session::SendEvent(NEVT_COOP_HOLDOUT, e);
            if (logIt)
                TO1_LOG("[holdout] host total=%d kills=%d spawned=%d alive=%d flags=%u encounter %u\n",
                    e.total, e.kills, e.spawned, e.alive, static_cast<unsigned>(e.flags), g_encEpoch);
        }

        void TickHoldoutClient()
        {
            static float s_next = 0.0f;
            if (g_clock < s_next) return;
            s_next = g_clock + 0.1f;
            const bool won = coop::wavecopy::HoldoutWon(g_hoRx.flags, g_hoRx.total, g_hoRx.kills, g_hoRx.alive);
            const bool fresh = g_hoRx.encEpoch == g_encEpoch && (won || g_clock - g_hoRxAt < 3.0f);
            if (!HoldoutHere()) return;
            // Observe before the first active host snapshot so an early local hit is counted, not healed.
            if (!HoldoutBuddyDead()) HoObserve();
            const CoopHoldoutEvent& h = g_hoRx;
            // During preparation, TickCoopDifficulty still needs the original
            // local quota and targets. Never save or scale a partner's gate.
            if (!coop::wavecopy::FollowHoldoutWave(fresh, HoActive(), h.flags)) {
                RestoreHoldoutGate();
                g_hoDoneAt = -1.0f;
                return;
            }
            if (h.total > 0 && HoGet(kHoTotal) != h.total) HoSet(kHoTotal, h.total);
            if (h.kills >= 0 && HoGet(kHoKills) != h.kills) HoSet(kHoKills, h.kills);   // our own 'npc-died ++ is overwritten
            if (h.buddyHp >= 0 && h.buddyHp <= 100 && !HoldoutBuddyDead()) {   // the shared pool
                HoRelayFallback();
                const int want = coop::wavecopy::HoldoutPoolShown(h.buddyHp, g_hoOwnDmg, h.buddyAck);
                if (want != g_hoLastHp && !HoldoutBuddyDead()) HoWrite(want);
                if (g_hoOwnDmg != g_hoOwnDmgSent || (g_hoOwnDmg && g_clock - g_hoOwnDmgAt >= 1.0f)) {
                    const CoopHoldoutDmgEvent d{ g_encEpoch, g_hoOwnDmg };
                    net::session::SendEvent(NEVT_COOP_HOLDOUT_DMG, d);
                    if (g_hoOwnDmg != g_hoOwnDmgSent)
                        TO1_LOG("[holdout-pool] client: our buddy took %u in total -> host (shown HP %d, encounter %u)\n",
                            static_cast<unsigned>(g_hoOwnDmg), want, g_encEpoch);
                    g_hoOwnDmgSent = g_hoOwnDmg;
                    g_hoOwnDmgAt = g_clock;
                }
            }
            if (!g_hoGate.Saved() && g_hoGate.Save(HoGet(kHoTgtA), HoGet(kHoTgtB)))
                TO1_LOG("[holdout] client: spawn gate follows the host (own targets %d/%d, host total=%d) encounter %u\n",
                    g_hoGate.a, g_hoGate.b, h.total, g_encEpoch);
            if (g_hoGate.Saved()) {
                const int ours = static_cast<int32_t>(DC::Call<"darray-count">(kHoWaveNpcs));
                const int tgt = (h.flags & 1) ? 0 : coop::wavecopy::HoldoutSpawnTarget(
                    h.spawned, ours, HoGet(kHoAlive), g_hoGate.a);
                if (tgt < 0) RestoreHoldoutGate();
                else {
                    HoSet(kHoTgtA, tgt); HoSet(kHoTgtB, tgt); HoSet(kHoTarget, tgt);
                }
            }
            // The host won. Our own test (kills >= total && alive == 0) normally follows within 0.2 s; an enemy
            // left alive only here (parked / never claimed) would block it, so after 3 s the manager is told.
            if (!(h.flags & 1)) { g_hoDoneAt = -1.0f; return; }
            if (g_hoDoneAt < 0.0f) g_hoDoneAt = g_clock;
            if (!g_hoForced && won && !HoldoutBuddyDead() && g_clock - g_hoDoneAt > 3.0f && HoGet(kHoAlive) > 0) {
                g_hoForced = true;
                DC::Call<"send-event">(kHoForceWin, kHoMgr);
                TO1_LOG("[holdout] client: host won, %d enemy(s) still alive here -> forced defense-complete-success encounter %u\n",
                    HoGet(kHoAlive), g_encEpoch);
            }
        }

        // CAPTURE (card mode 3) runs as DC state script ss-siege-manager on 'ss-siege-manager-1. Its safe-opened
        // bool is set only by the --all-- handler of event F2786D6D970855DC, which the safe sends on the LOCAL player's open;
        // 'npc-died with alive == 0 and enemies-defeated-wait-safe both need it before go('siege-complete-success). The safe is
        // picked per PC (from the first wave enemy's region), so one player's open never finished the partner's encounter.
        // Each PC now sends its own rising edge, and the other PC sends its manager the same event (no args).
        constexpr StringId64 kSgMgr     = 0x7BA5B53D5E75D495ull;   // ss-siege-manager-1
        constexpr StringId64 kSgOpened  = 0xAC80B5F4D5CFF795ull;   // safe opened (rogue-misc is-rogue-safe-opened?)
        constexpr StringId64 kSgSafe    = 0x2232EBFFE8CDF422ull;   // the safe this PC's manager picked (siege-safe-0..3)
        constexpr StringId64 kSgOpenEvt = 0xF2786D6D970855DCull;   // --all--: set the bool, hide the safe in listen mode, log, stat
        constexpr StringId64 kSgOpenHand = 0xCC8CE04DCED118C7ull;  // the safe was opened by hand: the end counts 10 s longer, time to collect
        constexpr StringId64 kSgSelfOpen = 0xB83E7D2DDC499BB7ull;  // bool on the SAFE (the manager has one of the same name): it opened itself and pays
        struct SgState {
            uint8_t tx = 0;                                        // CaptureFlags last sent
            uint8_t hostSafe = 0;                                  // guest: the host's safe + 1
            bool rx = false, applied = false, self = false;        // partner opened his / that counts here / ours opened itself
        } g_sg;

        // Which safe, where the enemies the guest runs gather and the hardpoint there (the script's own four sets)
        struct SgSite { StringId64 safe, zone, hard; };
        constexpr SgSite kSgSites[4] = {
            { SID("siege-safe-0"), SID("rgn-siege-0"), 0xB95102526316EFE0ull }, { SID("siege-safe-1"), SID("rgn-siege-1"), 0xB95103526316F193ull },
            { SID("siege-safe-2"), SID("rgn-siege-2"), 0xB95104526316F346ull }, { SID("siege-safe-3"), SID("rgn-siege-3"), 0xB95105526316F4F9ull } };
        int SgSiteOf(StringId64 safe)
        {
            for (int i = 0; i < 4; ++i) if (kSgSites[i].safe == safe) return i;
            return -1;
        }

        // Guest. The script takes the safe from where our first copy spawned, before it stood at the host's place: the two PCs could
        // defend different safes. Ours gives way to the host's, step by step as the script's own set-up of a safe.
        void FollowHostSafe(StringId64 own, int idx)
        {
            constexpr StringId64 kZone = 0x85E18474ECDEB730ull, kHard = 0x2ACC4EE5202FD8E8ull, kGlow = 0x250E267010C3ADFDull, kInUse = 0x6D70B7F0068B7914ull;
            const SgSite& o = kSgSites[idx];
            const SgSite& h = kSgSites[g_sg.hostSafe - 1];
            if (!ENTITY::DOES_EXIST(own) || static_cast<StringId64>(DC::Call<"get-script-state">(kSgMgr)) != SID("siege-wave-active")
                || DC::BoolResult(DC::Call<"get-boolean">(kInUse, own))) return;
            if (!ENTITY::DOES_EXIST(h.safe)) { DC::Call<"spawn-entity">(h.safe, 0ull, 0ull); return; }   // swapped at the next look
            DC::Call<"disable-nav-blocker-object">(own);
            DC::Call<"kill-entity">(own);
            DC::Call<"set-hardpoint-disabled">(o.hard);
            DC::Call<"set-symbol">(kSgSafe, h.safe, kSgMgr);
            DC::Call<"set-symbol">(kZone, h.zone, kSgMgr);           // the script moves its enemies there within 4 s
            DC::Call<"set-symbol">(kHard, h.hard, kSgMgr);
            DC::Call<"enable-nav-blocker-object">(h.safe);
            if (const auto loc = LOCATOR::GET_LOCATOR(h.safe))   // the script's own sphere: 1.3 m, beside the safe
                DC::Call<"disable-cover-aps-in-sphere">(LOCATOR::GET_LOCATOR_POSITION_PTR(DC::Call<"offset-locator">(loc, MEMORY::ALLOC_VECTOR({ 0.5f, 0.0f, -0.5f }))), 1.3f);
            DC::Call<"send-event">(0x71B05AFEE85EAA77ull, h.safe);
            DC::Call<"set-hardpoint-enabled">(h.hard);
            if (const uint64_t glow = DC::Call<"get-uint64">(kGlow, kSgMgr); DC::BoolResult(glow)) {
                DC::Call<"kill-particles">(glow, 0ull);
                DC::Call<"set-uint64">(kGlow, DC::Call<"spawn-particles-at-joint">(0xA58F2F1D6382DD37ull, h.safe, SID("root"), 0ull, 0ull, SID("root"), 2ull, 0ull, 2ull, 0ull), kSgMgr);
            }
            TO1_LOG("[safe] our safe %d gives way to the host's safe %d (encounter %u)\n", idx, g_sg.hostSafe - 1, g_encEpoch);
        }

        void TickCapture()
        {
            static float s_next = 0.0f;
            if (g_clock < s_next) return;
            s_next = g_clock + 0.25f;
            if (!coop::InNoReturn() || coop::InNoReturnHub() || !g_encEpoch || !ENTITY::DOES_EXIST(kSgMgr)) return;   // quiet like HoldoutHere
            const uint64_t r = DC::Call<"get-boolean">(kSgOpened, kSgMgr);
            const bool open = r != ~0ull && (r & 1) != 0;   // a missing native answers ~0
            const StringId64 own = DC::Call<"get-symbol">(kSgSafe, kSgMgr);
            const int idx = SgSiteOf(own);
            const bool isHost = net::session::IsHost();
            if (open && ENTITY::DOES_EXIST(own) && DC::BoolResult(DC::Call<"get-boolean">(kSgSelfOpen, own))) g_sg.self = true;
            if (const uint8_t now = coop::wavecopy::CaptureFlags(g_sg.tx, open, g_sg.self, g_sg.applied, isHost, idx); now != g_sg.tx) {
                if ((now & ~g_sg.tx) & 1) TO1_LOG("[safe] our safe was opened by hand -> partner told (encounter %u)\n", g_encEpoch);
                g_sg.tx = now;
                net::session::SendEvent(NEVT_COOP_CAPTURE, CoopCaptureEvent{ g_encEpoch, now });
            }
            if (!isHost && !open && g_sg.hostSafe && idx >= 0 && idx + 1 != g_sg.hostSafe) FollowHostSafe(own, idx);
            const bool waiting = static_cast<StringId64>(DC::Call<"get-script-state">(kSgMgr)) == SID("enemies-defeated-wait-safe");
            if (coop::wavecopy::CaptureOpenNow(g_sg.rx, open, g_sg.applied, coop::link::SharedLoot(), waiting)) {
                g_sg.applied = true;
                DC::Call<"send-event">(kSgOpenEvt, kSgMgr);
                DC::Call<"send-event">(kSgOpenHand, kSgMgr);       // after the open one: without it the end would hang
                TO1_LOG("[safe] partner opened its safe -> ours marked open (encounter %u)\n", g_encEpoch);
            }
            // SHARED LOOT: one safe for both. Ours stayed usable and spawned its five items, coins included, a second time.
            // Checked again: in its idle state the script re-enables it when the fight starts or ends (event 3AA6948A3701E4B4).
            if (g_sg.applied && coop::link::SharedLoot()) {
                const StringId64 safe = DC::Call<"get-symbol">(kSgSafe, kSgMgr);
                if (DC::BoolResult(safe) && DC::BoolResult(DC::Call<"interactable-enabled?">(safe))) {
                    DC::Call<"interactable-disable">(safe);
                    TO1_LOG("[safe] SHARED LOOT: the partner's safe was the one -> ours %016llX closed for us (encounter %u)\n",
                        static_cast<unsigned long long>(safe), g_encEpoch);
                }
            }
        }

        // HUNTED timer (CoopHuntedEvent). Each PC counts its own seconds left in 'ss-survival-manager-1, so the
        // client ends ~1 s after the host at best (barrier head start) and anywhere else after a pause on either PC (enemysync
        // Tick stops while paused; the script waits in game time). A client ahead would finish, go to its score screens and stop
        // playing while the host's enemies still hunt its puppet. The host sends its count; the client takes it (HuntedFollowSecs).
        constexpr StringId64 kHuMgr  = 0xF07A029CDD71AF00ull;   // ss-survival-manager-1
        constexpr StringId64 kHuWave = 0xE9BECCD5ABBDB090ull;   // state 'survival-wave-active
        constexpr StringId64 kHuSecs = 0x19B824F707FA6DD5ull;   // int seconds left (= 'survival-max-time 26E6FE46943BBC7E at wave start)
        CoopHuntedEvent g_huTx{}, g_huRx{};
        float g_huTxNext = 0.0f, g_huTxAt = -100.0f, g_huRxAt = -100.0f;
        int   g_huFixLogs = 0;
        // HuntedSpawnNow
        constexpr StringId64 kHuCountdown = 0x8E23FC1B281A6525ull;   // int seconds to the next spawn
        constexpr StringId64 kHuSpawnDue  = 0x4B254349F5A1DE6Dull;   // bool: the spawner may spawn (waits for a free slot)
        constexpr StringId64 kHuEvery     = 0xAB1B11590996DA64ull;   // int seconds from one spawn to the next (the count starts there again)
        StringId64 g_huMissing = 0;                                  // a living host enemy that never spawned here (OnHostState)
        float      g_huMissingAt = -100.0f;
        std::unordered_set<StringId64> g_huCaughtUp;                 // one catch-up per enemy

        bool HuntedRead(CoopHuntedEvent& e)            // quiet like HoldoutHere: only with the manager present
        {
            if (!coop::InNoReturn() || coop::InNoReturnHub() || !g_encEpoch || !ENTITY::DOES_EXIST(kHuMgr)) return false;
            e.encEpoch = g_encEpoch;
            e.flags = static_cast<StringId64>(DC::Call<"get-script-state">(kHuMgr)) == kHuWave ? 1 : 0;
            if (!e.flags) return false;
            const int seconds = static_cast<int32_t>(DC::Call<"get-int32">(kHuSecs, kHuMgr));
            if (!coop::wavecopy::AcceptHuntedSeconds(true, seconds, 0)) return false;
            e.secsLeft = static_cast<int16_t>(seconds);
            return true;
        }

        void TickHuntedHost()
        {
            if (g_clock < g_huTxNext) return;
            g_huTxNext = g_clock + 0.25f;
            CoopHuntedEvent e{};
            if (!HuntedRead(e)) return;
            if (std::memcmp(&e, &g_huTx, sizeof(e)) == 0 && g_clock - g_huTxAt < 1.0f) return;
            g_huTx = e;
            g_huTxAt = g_clock;
            net::session::SendEvent(NEVT_COOP_HUNTED, e);
        }

        void TickHuntedClient()
        {
            static float s_next = 0.0f;
            const bool missing = g_huMissing && g_clock - g_huMissingAt < 0.3f && !ENTITY::DOES_EXIST(g_huMissing);
            if (g_clock < s_next && !missing) return;                                                       // 4 Hz, a missing enemy at once
            s_next = g_clock + 0.25f;
            if (!(g_huRx.flags & 1) || g_huRx.encEpoch != g_encEpoch || g_clock - g_huRxAt > 1.5f) return;   // host quiet / paused / not in the wave
            CoopHuntedEvent mine{};
            if (!HuntedRead(mine) || !(mine.flags & 1)) return;
            if (missing) {
                const int cd = static_cast<int32_t>(DC::Call<"get-int32">(kHuCountdown, kHuMgr));
                if (coop::HuntedSpawnNow((DC::Call<"get-boolean">(kHuSpawnDue, kHuMgr) & 1) != 0, cd)) {
                    // what the script does when its own count ends (cutting the count to 1 cost up to 1 s: the count is 1 Hz)
                    DC::Call<"set-boolean">(kHuSpawnDue, 1ull, kHuMgr);
                    DC::Call<"set-int32">(kHuCountdown, static_cast<int32_t>(DC::Call<"get-int32">(kHuEvery, kHuMgr)), kHuMgr);
                    g_huCaughtUp.insert(g_huMissing);
                    TO1_LOG("[hunted] client: the host's %016llX is not here yet -> it spawns now, not in %d s (#%zu)\n",
                        static_cast<unsigned long long>(g_huMissing), cd, g_huCaughtUp.size());
                }
            }
            const int tgt = coop::HuntedFollowSecs(g_huRx.secsLeft, mine.secsLeft);
            if (tgt < 0) return;
            DC::Call<"set-int32">(kHuSecs, tgt, kHuMgr);
            if (++g_huFixLogs <= 20 || g_huFixLogs % 50 == 0)
                TO1_LOG("[hunted] client: host has %d s left, ours %d -> set to %d (encounter %u, #%d)\n", g_huRx.secsLeft, mine.secsLeft, tgt, g_encEpoch, g_huFixLogs);
        }

        // card modifier "slow time on headshot" (ss-modifier-slow-time-headshot). Only the shooter's game slowed (its
        // update block refreshes set-clock-multiplier/f every frame while bool kStOn is set), so the other PC kept full speed: the
        // host's slowed enemies streamed to a full-speed client, the slowed PC's game clocks (HUNTED / time limit) fell behind.
        // Now each PC sends its start / extend edge and the other PC writes the same timer + bool into its own modifier: both slow
        // for the same time, the HUD bar and the end (timer expiry clears the bool) stay native. Both roles, any enemy owner.
        constexpr StringId64 kStEnt   = 0xDEF781BEA8E799AEull;   // the modifier's entity (modifier-definitions record +0x20)
        constexpr StringId64 kStOn    = 0x4E0F68C8352AE75Cull;   // bool: the per-frame clock request runs
        constexpr StringId64 kStTimer = 0x01152F25995D42D3ull;   // float timer (start-timer == set-float); its expiry clears kStOn
        uint16_t g_stTxSeq = 0, g_stRxSeq = 0;
        bool     g_stRxAny = false, g_stPrevOn = false;
        float    g_stPrev = 0.0f;                                // our timer at the last poll, or the value we wrote
        int      g_stLogs = 0;

        bool SlowTimeRead(float& secs, bool& on)                 // quiet like HoldoutHere: only with the modifier present
        {
            if (!coop::InNoReturn() || coop::InNoReturnHub() || !g_encEpoch || !ENTITY::DOES_EXIST(kStEnt)) return false;
            const uint64_t b = DC::Call<"get-boolean">(kStOn, kStEnt);
            on = b != ~0ull && (b & 1) != 0;                     // a missing native answers ~0
            secs = floatFromUint64(DC::Call<"get-float">(kStTimer, kStEnt));
            if (!std::isfinite(secs)) secs = 0.0f;
            return true;
        }

        void TickSlowTime()
        {
            float secs = 0.0f;                                   // every frame: 0.05 s of g_clock is long while time is slow
            bool on = false;
            if (!SlowTimeRead(secs, on)) { g_stPrev = 0.0f; g_stPrevOn = false; return; }
            if (coop::SlowTimeStarted(g_stPrevOn, g_stPrev, on, secs)) {
                const CoopSlowTimeEvent e{ g_encEpoch, ++g_stTxSeq, secs };
                net::session::SendEvent(NEVT_COOP_SLOWTIME, e);
                if (++g_stLogs <= 400) TO1_LOG("[slowtime] our headshot slowed time (%.2f s left) -> partner told (encounter %u)\n", secs, g_encEpoch);
            }
            g_stPrev = secs;
            g_stPrevOn = on;
        }

        // card modifier "time limit" (ss-modifier-time-limit). Its timer runs while an ASSAULT wave is active and each
        // PC's waves end on its own count (the client's last follower dies when the host's kill arrives), and a pause on either PC
        // stops only that clock; at 0 it kills the local player (then wipes both), so the client's earlier end lost runs the
        // host still had time for. The host sends its seconds left; the client takes them (TimeLimitFollowSecs).
        constexpr StringId64 kTlEnt   = 0x944B30354F09499Full;   // the modifier's entity
        constexpr StringId64 kTlTimer = 0x2D6F1E730C9054F2ull;   // float timer (get-timer-value == get-float)
        CoopTimeLimitEvent g_tlTx{}, g_tlRx{};
        float g_tlTxNext = 0.0f, g_tlTxAt = -100.0f, g_tlRxAt = -100.0f;
        int   g_tlFixLogs = 0;

        bool TimeLimitRead(float& secs)
        {
            if (!coop::InNoReturn() || coop::InNoReturnHub() || !g_encEpoch || !ENTITY::DOES_EXIST(kTlEnt)) return false;
            const uint64_t raw = DC::Call<"get-float">(kTlTimer, kTlEnt);
            if (raw == ~0ull) return false; // no synthetic zero on a failed timer read
            secs = floatFromUint64(raw);
            return std::isfinite(secs) && secs >= 0.0f && secs <= 3600.0f;
        }

        void TickTimeLimitHost()
        {
            if (g_clock < g_tlTxNext) return;
            g_tlTxNext = g_clock + 0.25f;
            float secs = 0.0f;
            if (!TimeLimitRead(secs)) return;
            const CoopTimeLimitEvent e{ g_encEpoch, std::round(secs * 10.0f) / 10.0f };
            if (std::memcmp(&e, &g_tlTx, sizeof(e)) == 0 && g_clock - g_tlTxAt < 1.0f) return;
            g_tlTx = e;
            g_tlTxAt = g_clock;
            net::session::SendEvent(NEVT_COOP_TIMELIMIT, e);
        }

        void TickTimeLimitClient()
        {
            static float s_next = 0.0f;
            if (g_clock < s_next) return;
            s_next = g_clock + 0.25f;
            if (g_tlRx.encEpoch != g_encEpoch || g_clock - g_tlRxAt > 1.5f) return;   // host quiet / paused / other encounter
            float mine = 0.0f;
            if (!TimeLimitRead(mine)) return;
            const float tgt = coop::TimeLimitFollowSecs(g_tlRx.secsLeft, mine);
            if (tgt < 0.0f) return;
            DC::Call<"set-float">(kTlTimer, tgt, kTlEnt);
            if (++g_tlFixLogs <= 20 || g_tlFixLogs % 50 == 0)
                TO1_LOG("[timelimit] client: host has %.1f s left, ours %.1f -> set to the host's (encounter %u, #%d)\n", g_tlRx.secsLeft, mine, g_encEpoch, g_tlFixLogs);
        }

        // card modifier "invisible enemies" (ss-modifier-invisible-enemies, entity C526B3D9F59E70B6) fades an enemy in
        // on its own damage event. A partner's gunshot on our copy only sets its health (OnEvent "partner shot"), so the enemy the
        // partner was shooting stayed invisible here. Its own reveal event (sent by itself when a melee ends: not yet fading ->
        // CF3FEC446B474973 flash and fade) is sent for it instead.
        constexpr StringId64 kInvEnt    = 0xC526B3D9F59E70B6ull;
        constexpr StringId64 kInvReveal = 0x439B7ADCE8BE9642ull;

        void RevealInvisibleCopy(StringId64 npc)
        {
            if (!npc || !ENTITY::DOES_EXIST(kInvEnt)) return;
            DC::Call<"send-event">(kInvReveal, kInvEnt, MEMORY::NEW_BOXED_VALUE(BoxedValueType::kSymbol, npc));
        }

        // BOSS Super Slaver (ss-super-slaver-fight-1). Its reinforcement lambda (012BF62E3D79E6E0) picks reinforcement group 1
        // or 2 by OUR player's distance and marks each spawned group in a 'self boolean; with both set it spawns nothing. Each PC picked
        // its own group: the client's other group stayed parked (AI off, alive) and its ss-boss-manager never saw 0 enemies left. The
        // client marks both groups spawned, so only the host picks; the host's group comes here by name (Reconcile).
        constexpr StringId64 kSlvFight  = 0xA65B0C6C4DAF8BBAull;   // ss-super-slaver-fight-1
        constexpr StringId64 kSlvGroup1 = 0x1E9438619BBEB313ull;   // group 1 ('6D48D20403E83912) spawned
        constexpr StringId64 kSlvGroup2 = 0x05E5122B09CD6178ull;   // group 2 ('91BD25E015828EB7) spawned

        void TickSuperSlaverClient()
        {
            static float s_next = 0.0f;
            static bool s_logged = false;
            if (g_clock < s_next) return;
            s_next = g_clock + 0.5f;
            if (!ENTITY::DOES_EXIST(kSlvFight)) { s_logged = false; return; }
            if (!coop::IsPlacedWithHost()) return;   // no Reconcile: keep the game's own reinforcements
            int set = 0;
            for (const StringId64 v : { kSlvGroup1, kSlvGroup2 }) {
                const uint64_t b = DC::Call<"get-boolean">(v, kSlvFight);
                if (b != ~0ull && !(b & 1)) { DC::Call<"set-boolean">(v, 1ull, kSlvFight); ++set; }
            }
            if (set && !s_logged) {
                s_logged = true;
                TO1_LOG("[slaver-rf] client: own reinforcement picks off (%d marked), the host's groups come by name (encounter %u)\n", set, g_encEpoch);
            }
        }

        // WAVE CLOCK. ASSAULT / CAPTURE / HUNTED count down to each wave in their manager's preparation / recovery
        // state (int, -1 per wait(1), the loop ends below 0, then wait(2) + wave-manager-spawn-next-wave! + ++waves). Each PC
        // PAUSES its own count while its own player is at a workbench (ss-workbench broadcasts E67510AD44CA2C61 / 6F37B31AE2DE8161)
        // or in the player menu (9581FCED51134A8B / 3EB18A0F7DE77D9E): the loop then burns a pause budget (20 s per encounter)
        // instead. So one player at the bench between waves spawned that PC's next wave up to 20 s later: host enemies invisible
        // on the client ("[nr-wave-missing]"), or the client's own wave parked, then let loose after 12 s ("never claimed").
        // Host -> client 4 Hz on change / 1 Hz; the client takes the host's pause bool + budget and count (WaveClockFollow) and
        // goes at once when the host already spawned the wave. A client still in a wave the host has finished kills, after 6 s,
        // what is alive here and not on the host's list (those keep 'assault-wave-active / 'siege-wave-active open forever).
        struct WaveClockMode {
            StringId64 mgr, prep, wave, rec;   // process, states (rec 0: none)
            StringId64 prepSecs, recSecs;      // countdown ints of prep / rec
            StringId64 pause, budget;          // pause bool, pause budget int (seconds)
            bool killStale;                    // the wave ends when its enemies are dead (not HUNTED: a timer)
            const char* name;
            bool hudArg1 = true;               // the HUD start's first bool as the manager sends it (hard assault: secs only = false)
            bool countsWaves = true;           // int 72E01BEEBCB61949 counts the waves (HOLDOUT: 1 once its wave runs)
            StringId64 escape = 0, door = 0;   // hard assault: escape countdown state, and the exit door state before it
        };
        constexpr StringId64 kSgSecs   = 0x63BC094B91169DCCull;   // CAPTURE: int seconds left at the safe
        constexpr StringId64 kWcWaves  = 0x72E01BEEBCB61949ull;   // int waves spawned so far (all three managers)
        constexpr StringId64 kWcTimer  = 0x5D3F19ABB2853A53ull;   // rogue-ui--get-t2r-timer-path (HUD timer widget)
        constexpr StringId64 kWcStart  = 0xEE5E3BFEEEE0C4C0ull;   // timer event: start (f32 secs, bool, bool), as the managers send it
        constexpr StringId64 kWcPause  = 0xED6D674B86C6AD1Bull;   // timer event: paused, show the budget (f32)
        constexpr StringId64 kWcResume = 0xC036017E26DD046Aull;   // timer event: resume
        constexpr WaveClockMode kWcModes[] = {
            { 0x4360F62C7057591Dull, 0x25CA1BFB9AE29B3Cull, 0xA3EC5D54575BD337ull, 0x1E9C2F8E21BF450Aull,       // ss-assault-manager-1
              0x43BB5B02C306A900ull, 0xF41F3CA3F2CE93BCull, 0x21CBB622752B12CDull, 0x3DEE4C07855707E3ull, true, "ASSAULT" },
            { kSgMgr, 0xF8BC213840BAE89Cull, 0x6D1B3B96FDEA5397ull, 0xE85D58424947FD6Aull,                      // ss-siege-manager-1
              0x15A973F3FAB7FEE0ull, 0xE2519ABB9341059Cull, 0x0C9CF189F797032Dull, 0x824105774E1CA743ull, true, "CAPTURE" },
            { kHuMgr, 0xCB8A083C902BBEF3ull, kHuWave, 0,                                                       // prep only: follows the wave
              kHuSecs, 0, 0x532200D143C3B61Aull, 0xDF79B395AFA8F2D6ull, false, "HUNTED" },
            // Brewery 'ss-hard-assault-manager-1: 'preparation counts 50E4 down (loop ends at 0), 'spawn-wave, 'wave-active.
            // Its pause bool 7B7A22CEC7E94043 is read by the loop but set by no DC module (no bench / menu handler): no pause here.
            { 0xE34A60098AFA61DDull, 0xD3B8B328EA0A1A9Aull, 0xCB18826EDBB24A95ull, 0,
              0x50E48AAA9EE973DEull, 0, 0, 0, false, "HARD ASSAULT", false, true, 0xE4A9455D48A841C5ull, 0x59741A48742C1C62ull },
            // HOLDOUT 'ss-defense-manager-1 (ss-prep-defense-manager): 'defense-preparation counts 3646 down with the same
            // pause / budget handlers as ASSAULT, then 'defense-wave-active (one long wave, H1 gates its spawns)
            { kHoMgr, 0x8A75B7279F32697Full, 0x6E08605CA2014404ull, 0,
              0x3646E757838616B9ull, 0, 0x7709BE792F8D874Eull, 0x1E3C5B8AD771D96Aull, false, "HOLDOUT", true, false },
        };
        constexpr uint8_t kWcFlagWant  = 2;      // flags bit1: the sender's own player is at a workbench / in the player menu
        constexpr uint8_t kWcLightning = 0xF0;   // mode: arcade lightning flash (wave = flash count), see TickLightning
        CoopWaveClockEvent g_wcTx{}, g_wcRx{};
        float   g_wcTxNext = 0.0f, g_wcTxAt = -100.0f, g_wcRxAt = -100.0f, g_wcStaleSince = -1.0f;
        uint8_t g_wcSeq = 0, g_wcStaleWave = 0;
        int     g_wcFixLogs = 0;
        bool    g_wcPeerWant = false, g_wcHeld = false, g_wcWantTx = false, g_wcEscaped = false;
        uint8_t g_wcPeerSeq = 0, g_wcPeerMode = 0, g_wcPeerPhase = 0, g_wcPhaseTx = 0;
        float   g_wcPeerAt = -100.0f, g_wcWantTxAt = -100.0f, g_wcLocalOffAt = -100.0f;
        // Brewery hard assault exit on the PC that follows the partner's escape (WaveClockEscape). The manager's 46BD handler
        // (state 59741A48742C1C62 of ss-hard-assault-manager) runs only for the LOCAL player's use: interactable-
        // disable(56B4..), spawn-entity on each symbol of its module darray 807F246FFCFBEE39 (8 boxed symbols, ss-hard-assault-manager.bin
        // +0x190 -> +0x368: ItemPickups / a weapon at the door), animate_(door, 'open, {10: get-object-locator(door), 28: 0.3}),
        // animate_('player ..), go E4A9. The follower got only the go: its door stayed shut and the escape pickups never spawned.
        constexpr StringId64 kHaExitDoor = 0xFCED4916A113D9BDull;   // SimpleObject spawner (t2r-brewery-hard-assault-script-ingame.pak)
        constexpr StringId64 kHaExitUse  = 0x56B402AA77333DDBull;   // its ConversationPiece interactable
        constexpr StringId64 kHaExitLoot[] = { 0xA8CF14308E44E11Dull, 0xA8CF11308E44DC04ull, 0x61E81FC671AE3596ull, 0x61E81EC671AE33E3ull,
                                               0xB67C475A77E42126ull, 0xB67C465A77E41F73ull, 0xB67C455A77E41DC0ull, 0x7A232DCEBFDFF42Eull };
        float   g_wcDoorAt = -1.0f;                                  // >= 0: open the exit door here from this time on (3 s window)

        int32_t WcInt(StringId64 var, StringId64 mgr) { return static_cast<int32_t>(DC::Call<"get-int32">(var, mgr)); }

        bool WaveClockRead(CoopWaveClockEvent& e, const WaveClockMode*& mode, StringId64& secsVar)   // quiet: only with a manager
        {
            mode = nullptr;
            secsVar = 0;
            if (!coop::InNoReturn() || coop::InNoReturnHub() || !g_encEpoch) return false;
            for (const WaveClockMode& m : kWcModes) if (ENTITY::DOES_EXIST(m.mgr)) { mode = &m; break; }
            if (!mode) return false;
            const StringId64 st = static_cast<StringId64>(DC::Call<"get-script-state">(mode->mgr));
            secsVar = st == mode->prep ? mode->prepSecs : (mode->rec && st == mode->rec) ? mode->recSecs : 0;
            const uint64_t p = mode->pause ? DC::Call<"get-boolean">(mode->pause, mode->mgr) : 0;   // 0 = no pause in this mode
            e.encEpoch = g_encEpoch;
            e.mode = static_cast<uint8_t>(mode - kWcModes + 1);
            e.phase = secsVar ? 1 : st == mode->wave ? 2 : (mode->escape && st == mode->escape) ? 3 : 0;   // 3 = escape countdown
            e.wave = mode->countsWaves ? static_cast<uint8_t>(std::clamp(WcInt(kWcWaves, mode->mgr), 0, 255))
                                       : static_cast<uint8_t>(e.phase == 2 ? 1 : 0);
            e.secs = static_cast<int16_t>(secsVar ? std::clamp(WcInt(secsVar, mode->mgr), -1, 3600) : -1);
            if (e.phase == 2 && mode->mgr == kSgMgr && DC::BoolResult(DC::Call<"get-boolean">(SID("siege-wave-active?"), kSgMgr))
                && !DC::BoolResult(DC::Call<"get-boolean">(kSgOpened, kSgMgr)))   // an opened safe stops its script's count
                e.secs = static_cast<int16_t>(std::clamp(WcInt(kSgSecs, kSgMgr), -1, 3600));   // secsVar stays 0: this is no wave countdown
            e.flags = (p != ~0ull && (p & 1)) ? 1 : 0;
            e.budget = mode->budget ? static_cast<uint8_t>(std::clamp(WcInt(mode->budget, mode->mgr), 0, 255)) : 0;
            return true;
        }

        // menu2-player-menu-active? = exe+F7DE10, bool(void), an "other" native (not DC::Call-able): true while the page
        // 'pc/menu-player-tabs/page-player-menu-tabs-pc' is on the hud menu stack EB22D2A512E236B3 (exe+F7A150 / exe+1B3EAF0 /
        // MenuStack_FindPage exe+1E3F390). That page's own script ss-hud2-proto-tab-bar broadcasts 9581 on start / 3EB1 on exit.
        __declspec(noinline) bool PlayerMenuActiveRaw()
        {
            using Fn = bool(__fastcall*)();
            __try { return reinterpret_cast<Fn>(g_base + 0xF7DE10)(); }
            __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
        }
        bool PlayerMenuOpen()
        {
            static int s_ok = -1;
            if (s_ok < 0) {
                static const uint8_t kSig[] = { 0x48, 0x83, 0xEC, 0x28, 0xE8, 0xE7, 0x36, 0xFA, 0x00, 0x48, 0x85, 0xC0, 0x74, 0x13, 0x48, 0x8B, 0xC8, 0xE8, 0x2A, 0xC3, 0xFF, 0xFF };
                uint8_t got[sizeof kSig] = {};
                s_ok = (SafeRW(g_base + 0xF7DE10, got, sizeof got, false) && std::memcmp(got, kSig, sizeof kSig) == 0) ? 1 : 0;
                if (!s_ok) TO1_LOG("[wave-clock] exe+F7DE10 (menu2-player-menu-active?) not as expected -> the player menu does not pause the shared countdown\n");
            }
            return s_ok == 1 && PlayerMenuActiveRaw();
        }
        // our own player at a workbench ('player 'in-workbench: ss-workbench sets it right before it broadcasts
        // E67510AD44CA2C61 and clears it right before 6F37B31AE2DE8161) or in the player menu: what pauses a manager's countdown
        bool WaveClockLocalWant()
        {
            return DC::Call<"fact-bool">(SID("player"), SID("in-workbench"), 0ull) == 1 || PlayerMenuOpen();
        }
        void WaveClockHud(bool paused, uint8_t budget)     // as the managers' own lambdas 169D6D32196F1753 / A25A821C23F73C83
        {
            if (!(DC::Call<"gui2-widget-exists?">(kWcTimer) & 1)) return;
            if (paused) DC::Call<"send-event">(kWcPause, kWcTimer, DC::Call<"new-boxed-value">(static_cast<uint64_t>(BoxedValueType::kF32), static_cast<float>(budget)));
            else DC::Call<"send-event">(kWcResume, kWcTimer);
        }
        // the partner is gone: a countdown his bench or menu had paused runs again
        void WaveClockUnpause()
        {
            for (const WaveClockMode& m : kWcModes) {
                if (!m.pause || !ENTITY::DOES_EXIST(m.mgr)) continue;
                if (DC::BoolResult(DC::Call<"get-boolean">(m.pause, m.mgr)) && !WaveClockLocalWant()) {
                    DC::Call<"set-boolean">(m.pause, 0ull, m.mgr);
                    WaveClockHud(false, 0);
                }
                return;
            }
        }
        // the door's animate_ params as the 46BD handler builds them (#%alloc-array 'single-frame 16 2 1; Animate_Common
        // exe+1878D00 reads arr+0 = entry pointers, arr+8 = count; entry key int +0, value +8): 10 = apReference = get-object-locator(door)
        // (exe+D45510 returns a fresh 0x50 BoundFrame copy of proc+0x100; Animate_Impl exe+187D0F0 case 10 takes it when
        // BoundFrame_IsValid exe+133E2C0 sees the 0x7FCCCCCC marker), 28 = 0.3 (case 0x1C, a float). Layout mismatch -> one zero entry.
        uint64_t ExitDoorParams()
        {
            const uint64_t loc = DC::Call<"get-object-locator">(kHaExitDoor);
            const uint64_t arr = MEMORY::ALLOC_ARRAY(16, 2, 1);
            const uintptr_t slots = (loc && loc != ~0ull && arr && arr != ~0ull && Rd<uint32_t>(arr + 8) == 2) ? Rd<uintptr_t>(arr) : 0;
            const float blend = 0.3f;
            uint32_t keys[2] = { 10u, 28u };
            uint64_t vals[2] = { loc, 0 };
            memcpy(&vals[1], &blend, sizeof blend);
            for (uint32_t i = 0; slots && i < 2; ++i) {
                const uintptr_t ent = Rd<uintptr_t>(slots + 8ull * i);
                if (!ent || !SafeRW(ent, &keys[i], sizeof keys[i], true) || !SafeRW(ent + 8, &vals[i], sizeof vals[i], true))
                    return MEMORY::ALLOC_ARRAY(16, 1, 1);
            }
            return slots ? arr : MEMORY::ALLOC_ARRAY(16, 1, 1);
        }
        // what the manager's use handler does besides the player's own clip, done when we follow the partner's escape.
        // Only the hard assault row has an escape state, so these names are that level's. Pickups: per-PC loot like every other one.
        void WaveClockOpenExit()
        {
            if (ENTITY::DOES_EXIST(kHaExitUse)) DC::Call<"interactable-disable">(kHaExitUse);
            int spawned = 0;
            for (StringId64 s : kHaExitLoot) if (!ENTITY::DOES_EXIST(s)) { DC::Call<"spawn-entity">(s, 0ull, 0ull); ++spawned; }
            const bool hadDoor = ENTITY::DOES_EXIST(kHaExitDoor);
            if (!hadDoor) DC::Call<"spawn-entity">(kHaExitDoor, 0ull, 0ull);   // we came from the wave: state 5974 never spawned it
            g_wcDoorAt = g_clock + 0.25f;                  // animate_ on a later frame (a fresh spawn may not have its anim control yet)
            TO1_LOG("[escape] partner's escape: our exit opens too (door %s, %d escape pickups spawned)\n", hadDoor ? "was there" : "spawned", spawned);
        }
        // both roles, every frame (cheap until WaveClockOpenExit arms it)
        void TickWaveClockDoor()
        {
            if (g_wcDoorAt < 0.0f || g_clock < g_wcDoorAt) return;
            if (!ENTITY::DOES_EXIST(kHaExitDoor)) {
                if (g_clock - g_wcDoorAt > 3.0f) { g_wcDoorAt = -1.0f; TO1_LOG("[escape] exit door never appeared here -> it stays shut\n"); }
                return;
            }
            g_wcDoorAt = -1.0f;
            ANIMATION::ANIMATE(kHaExitDoor, SID("open"), ExitDoorParams());
            TO1_LOG("[escape] exit door 'open played here (as the manager's own use)\n");
        }
        // Brewery hard assault exit. When the enemies are dead the manager spawns the exit door + its interactable
        // (state 5974); the LOCAL player's use (event 46BD with arg 56B402AA77333DDB) plays the door / player animation and goes
        // 'E4A9: 3 s, a 20 s escape countdown (FABA77B31C9DC36A), fade, 'encounter-complete. Each PC needed its own player at
        // the door. The partner's escape start now starts ours: the client follows from the wave too (host enemies are the
        // truth), the host only from its door state (its own enemies all dead).
        void WaveClockEscape(const WaveClockMode* m, uint8_t peerPhase, uint8_t myPhase, bool fromWave, const char* who)
        {
            if (!m->escape || peerPhase != 3 || myPhase == 3 || g_wcEscaped) return;
            const StringId64 st = static_cast<StringId64>(DC::Call<"get-script-state">(m->mgr));
            if (st != m->door && !(fromWave && st == m->wave)) return;
            g_wcEscaped = true;
            DC::Call<"force-state-change">(m->mgr, m->escape);
            WaveClockOpenExit();                           // the rest of the manager's own use handler (door, pickups)
            TO1_LOG("[wave-clock] %s %s: the partner started the escape countdown -> ours too (we were in %s, encounter %u)\n",
                who, m->name, st == m->door ? "the exit door state" : "the wave", g_encEpoch);
        }
        // host, before each send: the client's bench / menu edge pauses (and its leave resumes) our countdown, and the
        // client's escape start starts ours. Our own flag bit1 tells the client whether the pause is (also) ours.
        void WaveClockHostPeer(CoopWaveClockEvent& e, const WaveClockMode* m)
        {
            const bool fresh = g_wcPeerMode == e.mode && g_clock - g_wcPeerAt < 2.5f;
            const bool peerWant = fresh && g_wcPeerWant;
            const bool localWant = WaveClockLocalWant();
            if (localWant) e.flags |= kWcFlagWant;
            if (fresh) WaveClockEscape(m, g_wcPeerPhase, e.phase, false, "host");
            if (!m->pause) return;
            const int act = coop::WaveClockHostPause(peerWant, localWant, (e.flags & 1) != 0, g_wcHeld, e.phase, e.secs, e.budget);
            if (act > 0) g_wcHeld = true;
            else if (!peerWant) g_wcHeld = false;
            if (!act) return;
            DC::Call<"set-boolean">(m->pause, act > 0 ? 1ull : 0ull, m->mgr);
            WaveClockHud(act > 0, e.budget);
            e.flags = static_cast<uint8_t>(act > 0 ? (e.flags | 1) : (e.flags & ~1));
            TO1_LOG("[wave-clock] host %s: partner %s -> shared countdown %s (budget %u s, wave %u, encounter %u)\n", m->name,
                act > 0 ? "at a workbench / in the player menu" : "left the workbench / player menu", act > 0 ? "PAUSED" : "running",
                e.budget, e.wave, g_encEpoch);
        }
        // client -> host: our bench / menu state and our phase (escape start), on each edge and once a second
        void WaveClockSendWant(const CoopWaveClockEvent& mine, bool want)
        {
            if (!want && g_wcWantTx) g_wcLocalOffAt = g_clock;
            const bool edge = want != g_wcWantTx || mine.phase != g_wcPhaseTx;
            if (!edge && g_clock - g_wcWantTxAt < 1.0f) return;
            CoopWaveClockEvent w = mine;
            w.seq = ++g_wcSeq;
            w.flags = static_cast<uint8_t>(want ? kWcFlagWant : 0);
            net::session::SendEvent(NEVT_COOP_WAVECLOCK, w);
            if (want != g_wcWantTx)
                TO1_LOG("[wave-clock] client: our player %s -> host (phase %u, %d s, budget %u s, encounter %u)\n",
                    want ? "at a workbench / in the player menu" : "left the workbench / player menu", mine.phase, mine.secs, mine.budget, g_encEpoch);
            g_wcWantTx = want; g_wcPhaseTx = mine.phase; g_wcWantTxAt = g_clock;
        }

        void TickWaveClockHost()
        {
            if (g_clock < g_wcTxNext) return;
            g_wcTxNext = g_clock + 0.25f;
            CoopWaveClockEvent e{};
            const WaveClockMode* m = nullptr;
            StringId64 secsVar = 0;
            if (!WaveClockRead(e, m, secsVar)) return;
            WaveClockHostPeer(e, m);                       // the client's bench / menu / escape
            e.seq = g_wcTx.seq;
            if (std::memcmp(&e, &g_wcTx, sizeof(e)) == 0 && g_clock - g_wcTxAt < 1.0f) return;
            e.seq = ++g_wcSeq;
            g_wcTx = e;
            g_wcTxAt = g_clock;
            net::session::SendEvent(NEVT_COOP_WAVECLOCK, e);
        }

        void TickWaveClockClient()
        {
            static float s_next = 0.0f;
            if (g_clock < s_next) return;
            s_next = g_clock + 0.25f;
            CoopWaveClockEvent mine{};
            const WaveClockMode* m = nullptr;
            StringId64 secsVar = 0;
            const bool have = WaveClockRead(mine, m, secsVar);
            const bool localWant = have && WaveClockLocalWant();
            if (have) WaveClockSendWant(mine, localWant);
            if (!have || g_wcRx.encEpoch != g_encEpoch || g_wcRx.mode != mine.mode || g_clock - g_wcRxAt > 1.5f) {
                g_wcStaleSince = -1.0f;                    // host quiet / paused / another mode
                return;
            }
            WaveClockEscape(m, g_wcRx.phase, mine.phase, true, "client");
            if (mine.phase == 1) {
                const bool timerUi = (DC::Call<"gui2-widget-exists?">(kWcTimer) & 1) != 0;
                const bool hostPaused = (g_wcRx.flags & 1) != 0 && g_wcRx.secs >= 0;   // his count is over: a menu opened now must not hold ours
                // either player's bench / menu pauses both counts (the host folds our edge in), one budget (the host's)
                const bool want = coop::WaveClockClientPause(localWant, hostPaused, (g_wcRx.flags & kWcFlagWant) != 0, g_wcRx.budget, g_clock - g_wcLocalOffAt);
                if (m->pause && g_wcRx.phase == 1 && want != ((mine.flags & 1) != 0)) {
                    DC::Call<"set-int32">(m->budget, static_cast<int32_t>(g_wcRx.budget), m->mgr);
                    DC::Call<"set-boolean">(m->pause, want ? 1ull : 0ull, m->mgr);
                    if (timerUi && want)
                        DC::Call<"send-event">(kWcPause, kWcTimer, DC::Call<"new-boxed-value">(static_cast<uint64_t>(BoxedValueType::kF32), static_cast<float>(g_wcRx.budget)));
                    else if (timerUi) DC::Call<"send-event">(kWcResume, kWcTimer);
                    if (++g_wcFixLogs <= 30 || g_wcFixLogs % 50 == 0)
                        TO1_LOG("[wave-clock] client %s: shared countdown %s (host %s, ours %s, budget %u s) -> ours too (wave %u, encounter %u, #%d)\n",
                            m->name, want ? "PAUSED" : "running", hostPaused ? "paused" : "running", localWant ? "at bench / menu" : "free",
                            g_wcRx.budget, mine.wave, g_encEpoch, g_wcFixLogs);
                }
                const int tgt = coop::WaveClockFollow(g_wcRx.phase, g_wcRx.wave, g_wcRx.secs, mine.phase, mine.wave, mine.secs, m->killStale);
                if (tgt != coop::kWaveClockKeep) {
                    DC::Call<"set-int32">(secsVar, tgt, m->mgr);
                    if (timerUi && tgt >= 0 && !want)                   // was !hostPaused
                        DC::Call<"send-event">(kWcStart, kWcTimer,
                            DC::Call<"new-boxed-value">(static_cast<uint64_t>(BoxedValueType::kF32), static_cast<float>(tgt)),
                            DC::Call<"new-boxed-value">(static_cast<uint64_t>(BoxedValueType::kBool), m->hudArg1 ? 1ull : 0ull),   // per mode
                            DC::Call<"new-boxed-value">(static_cast<uint64_t>(BoxedValueType::kBool), 0ull));
                    if (++g_wcFixLogs <= 30 || g_wcFixLogs % 50 == 0)
                        TO1_LOG("[wave-clock] client %s: host wave %u phase %u %d s, ours wave %u %d s -> %s (encounter %u, #%d)\n",
                            m->name, g_wcRx.wave, g_wcRx.phase, g_wcRx.secs, mine.wave, mine.secs,
                            tgt < 0 ? "spawn ours now" : "set to the host's", g_encEpoch, g_wcFixLogs);
                }
                // kill-ended waves only (ASSAULT / CAPTURE): the host is still in the wave we finished -> no early wave here
                if (m->killStale && coop::WaveClockHold(g_wcRx.phase, g_wcRx.wave, mine.phase, mine.wave, mine.secs)) {
                    DC::Call<"set-int32">(secsVar, coop::kWaveClockHoldSecs, m->mgr);
                    static uint32_t s_holdKey = 0;
                    if (s_holdKey != ((g_encEpoch << 8) | mine.wave)) {
                        s_holdKey = (g_encEpoch << 8) | mine.wave;
                        TO1_LOG("[wave-clock] client %s: host still in wave %u (ours done, %d s left) -> our countdown held at %d s until the host counts down (encounter %u)\n",
                            m->name, mine.wave, mine.secs, coop::kWaveClockHoldSecs, g_encEpoch);
                    }
                }
            }
            if (m->mgr == kSgMgr && g_wcRx.phase == 2 && mine.phase == 2)   // the safe's clock: the same seconds on both screens
                if (const int t = coop::HuntedFollowSecs(g_wcRx.secs, mine.secs); t >= 0) DC::Call<"set-int32">(kSgSecs, t, kSgMgr);
            if (!m->killStale || !coop::WaveClockStale(g_wcRx.phase, g_wcRx.wave, mine.phase, mine.wave)) { g_wcStaleSince = -1.0f; return; }
            if (g_wcStaleSince < 0.0f || g_wcStaleWave != mine.wave) { g_wcStaleSince = g_clock; g_wcStaleWave = mine.wave; return; }
            if (g_clock - g_wcStaleSince < 6.0f) return;   // late host kills land within ~6 s
            if (!g_alive.have || g_clock - g_alive.at > 5.0f || g_alive.enemies.size() >= static_cast<size_t>(kMaxCoopAlive)) return;
            g_wcStaleSince = g_clock;                      // again in 6 s if the wave is still open
            int killed = 0;
            for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDead(npc) || npc == g_bossDeathNpc) continue;
                if (g_alive.enemies.count(npc) || g_followers.count(npc) || g_clientOwnedLocal.count(npc) || npc == g_rxAnimNpc || npc == g_rvNpc) continue;
                if (g_unclaimedHidden.count(npc)) KillPreKilled(npc, "stale wave");   // parked: dies out of sight
                else { g_known[npc] = { 0.0f, true }; ApplyDeath(npc); }               // as the H4 heal / enc-end leftovers
                ++killed;
            }
            TO1_LOG("[wave-clock] client %s: still in wave %u 6 s after the host finished it (host wave %u phase %u): %d enemy(s) the host never had killed (encounter %u)\n",
                m->name, mine.wave, g_wcRx.wave, g_wcRx.phase, killed, g_encEpoch);
        }

        // flooded-city arcade (boss) lightning. 'ss-flo-lightning-flash-manager-1 (placed by
        // t2r-flo-arcade-const-render-ingame.pak; scripts ss-flo- / ss-t2r-flo-lightning-flash-manager use the same SIDs) waits a
        // random 10..22 s timer B04C in state 1B48, then flashes (lights + thunder) in state A6D9 - per PC, so the two skies
        // flashed at different times. Host: each entry into A6D9 goes out (+ a 5 s keepalive). Client, while the host is heard:
        // holds bool A7AC (its track 620C keeps the timer paused while it is 1) and flashes on the host's edge with the script's
        // own event 0127 (A7AC := 0, go A6D9; back in 1B48 we hold it again). Host not heard for 12 s: our own random flashes.
        constexpr StringId64 kLfMgr   = 0x57114B25733526A1ull;   // ss-flo-lightning-flash-manager-1
        constexpr StringId64 kLfWait  = 0x1B48DBF6D8659797ull;   // state: the random timer runs
        constexpr StringId64 kLfFlash = 0xA6D911CF8A98F722ull;   // state: flash + thunder
        constexpr StringId64 kLfHold  = 0xA7AC7A1FCF76D8C7ull;   // bool: 1 = timer paused (also the task gate's "no lightning")
        constexpr StringId64 kLfNow   = 0x0127E65916C2CAB4ull;   // event: flash now
        uint8_t g_lfSeq = 0, g_lfRxSeq = 0;
        bool    g_lfRxNew = false, g_lfIn = false;
        bool    g_lfHeld = false;                         // we set the hold bool (only then do we give it back)
        float   g_lfNextCheck = 0.0f, g_lfTxAt = -100.0f, g_lfRxAt = -100.0f;

        void ResetLightning(bool release)
        {
            // Only release a pause we installed, and only on the surviving manager.
            if (release && g_lfHeld && ENTITY::DOES_EXIST(kLfMgr)
                && static_cast<StringId64>(DC::Call<"get-script-state">(kLfMgr)) == kLfWait)
                DC::Call<"set-boolean">(kLfHold, 0ull, kLfMgr);
            g_lfHeld = g_lfRxNew = g_lfIn = false;
            g_lfRxAt = g_lfTxAt = -100.0f;
            g_lfNextCheck = 0.0f;
        }

        void RefreshClockRoute()
        {
            static coop::wavecopy::ClockRoute route;
            if (!route.Changed(net::session::ConnectionGeneration())) return;
            // Forget peer sequence windows, never locally owned pause flags. The next tick must still release those holds.
            // A guest who joins again starts his damage totals at 0: ours too, or every hit from before counts a second time.
            for (auto& [npc, k] : g_known) k.damage = {};
            g_hoPeerDmg = static_cast<uint16_t>(g_hoPeerPending);
            g_hoRx = {}; g_huRx = {}; g_tlRx = {}; g_wcRx = {};
            g_hoRxAt = g_huRxAt = g_tlRxAt = g_wcRxAt = g_wcPeerAt = g_lfRxAt = -100.0f;
            g_hoDoneAt = g_wcStaleSince = -1.0f;
            g_stRxAny = g_lfRxNew = g_wcPeerWant = false;
            g_wcPeerMode = g_wcPeerPhase = 0;
            g_hoTxAt = g_huTxAt = g_tlTxAt = g_wcTxAt = g_wcWantTxAt = g_lfTxAt = -100.0f;
        }

        void TickLightning()
        {
            if (g_clock < g_lfNextCheck) return;
            if (!coop::InNoReturn() || coop::InNoReturnHub() || !g_encEpoch || !ENTITY::DOES_EXIST(kLfMgr)) { g_lfNextCheck = g_clock + 1.0f; g_lfIn = false; g_lfHeld = false; return; }   // g_lfHeld
            const StringId64 st = static_cast<StringId64>(DC::Call<"get-script-state">(kLfMgr));
            if (net::session::IsHost()) {                  // every frame while the manager exists: a flash state can be short
                const bool in = st == kLfFlash, edge = in && !g_lfIn;
                g_lfIn = in;
                if (!edge && g_clock - g_lfTxAt < 5.0f) return;
                if (edge) ++g_lfSeq;
                CoopWaveClockEvent e{};
                e.encEpoch = g_encEpoch; e.mode = kWcLightning; e.wave = g_lfSeq; e.seq = ++g_wcSeq; e.secs = -1;
                net::session::SendEvent(NEVT_COOP_WAVECLOCK, e);
                g_lfTxAt = g_clock;
                return;
            }
            g_lfNextCheck = g_clock + 0.1f;
            if (g_clock - g_lfRxAt > 12.0f && g_lfHeld && st == kLfWait) {   // host not heard: our own timer again (was held for good)
                DC::Call<"set-boolean">(kLfHold, 0ull, kLfMgr);
                g_lfHeld = false;
            }
            if (g_clock - g_lfRxAt > 12.0f || st != kLfWait) return;   // host not heard: ours; mid-flash: wait for the timer state
            if (g_lfRxNew) {
                g_lfRxNew = false;
                DC::Call<"send-event">(kLfNow, kLfMgr);
                g_lfHeld = false; // the native flash event clears A7AC
                return;
            }
            const uint64_t hold = DC::Call<"get-boolean">(kLfHold, kLfMgr);
            if (hold != ~0ull && !(hold & 1)) { DC::Call<"set-boolean">(kLfHold, 1ull, kLfMgr); g_lfHeld = true; }   // g_lfHeld
        }

        // ENCOUNTER END SYNC. Each PC's own state script 'ss-encounter-manager-1 ends the encounter: in state
        // 'encounter its events 'encounter-complete / 'run-complete go('encounter-success), and each mode manager broadcasts
        // 'encounter-complete from its *-complete-success state (boss: 'run-complete). An enemy alive only on the client
        // (parked / never claimed / kill lost) or a mode test evaluated locally kept the client in 'encounter after the host
        // finished (CAPTURE: 78 s), and the next encounter's barrier then waited on it. Both PCs send their success
        // edge once per epoch; only the client acts on the host's (the host never follows the client: an enemy that never
        // spawned there ends the client's early). From the other PC's edge on nobody can die here any more (EncounterDecided). Client, from the host's edge: +6 s kill local leftovers (not HUNTED, a
        // timer, or boss), +9 s the mode's own success path, +20 s 'encounter-complete straight to the encounter manager.
        constexpr StringId64 kEmMgr       = 0x497AF998F2826F83ull;   // ss-encounter-manager-1
        constexpr StringId64 kEmEncounter = 0x7CE3A5D28BE64F9Aull;   // state 'encounter
        constexpr StringId64 kEmRunWait   = 0x860726577DC9B85Aull;   // state 'wait-for-post-flow-run-complete
        constexpr StringId64 kEmSuccess   = 0x96D87EA8EC544E00ull;   // bool 'encounter-success (state encounter-success sets it)
        constexpr StringId64 kEmComplete  = 0xF81314C1C3EEF092ull;   // event 'encounter-complete
        constexpr StringId64 kStDisabled  = 0x0FA3391DB68E4425ull;   // mode managers: state 'disabled
        constexpr StringId64 kBossMgr     = 0x0AC01FF2223E95EFull;   // ss-boss-manager-1
        struct EncMode {
            StringId64 mgr, success;   // process, its *-complete-success state
            uint8_t how;               // 1 send kHoForceWin (--all--: go(success) unless game over), 2 force-state-change, 0 none
            bool killLeft;             // the host's success means every enemy is dead
            const char* name;
            StringId64 over = 0;       // its state before success, entered with nobody left to fight
        };
        constexpr EncMode kEncModes[] = {
            // Brewery has its own final state broadcasting encounter-complete (no force-win handler).
            { 0xE34A60098AFA61DDull, 0xE4A9455D48A841C5ull, 2, true, "HARD ASSAULT", 0x59741A48742C1C62ull },   // waits for the exit door, without a limit
            { 0x4360F62C7057591Dull, 0x91698ECF1F8F341Aull, 1, true,  "ASSAULT" },   // ss-assault-manager-1
            { 0xF07A029CDD71AF00ull, 0xBC4703430CB5ED93ull, 1, false, "HUNTED" },    // ss-survival-manager-1 (timer)
            { kHoMgr,                0x4195DA2D83C1DD7Full, 1, true,  "HOLDOUT" },
            { kSgMgr,                0x10F96CB5E86C207Aull, 2, true,  "CAPTURE", SID("enemies-defeated-wait-safe") },   // no F895 handler in ss-siege-manager. The safe: up to 30 s
            { kBossMgr,              0xAC583B1BCF5C2AB3ull, 2, true,  "BOSS", 0xB12D66209C05A6F2ull },   // its own ending: also on any 'npc-died with nobody left. The Rat King dies first
        };
        bool    g_eeTx = false, g_eeRx = false, g_eeLogged = false;
        float   g_eeRxAt = -1.0f;   // g_clock when the partner's edge arrived
        uint8_t g_eeDone = 0;       // client: bit per step done
        bool    g_eeWonTx = false;  // the partner knows that the fight is won here
        float   g_eeWonAt = -1.0f;  // g_clock when the partner's fight was won; never g_eeRx, that starts the forced ending
        std::atomic<bool> g_eeDecided{ false };   // EncounterDecided, worked out once per frame

        // The mode's own script knows that the fight is over 5 s and more (CAPTURE's safe: 30) before ss-encounter-manager-1 says "won", and only HUNTED
        // and BOSS make our player invincible in between: a late blast, fire or a bleed-out there lost a won round.
        bool FightWon()
        {
            if (!g_encEpoch || !coop::InNoReturn() || coop::InNoReturnHub()) return false;
            for (const EncMode& x : kEncModes) {
                const StringId64 st = ENTITY::DOES_EXIST(x.mgr) ? static_cast<StringId64>(DC::Call<"get-script-state">(x.mgr)) : 0;
                if (st && (st == x.success || st == x.over)) return true;
            }
            return false;
        }

        void TickEncEnd()
        {
            static float s_next = 0.0f;
            if (g_clock < s_next) return;
            s_next = g_clock + 0.25f;
            if (!coop::InNoReturn() || coop::InNoReturnHub() || !g_encEpoch || !ENTITY::DOES_EXIST(kEmMgr)) return;
            const StringId64 st = static_cast<StringId64>(DC::Call<"get-script-state">(kEmMgr));
            const uint64_t b = st == kEmRunWait ? DC::Call<"get-boolean">(kEmSuccess, kEmMgr) : 0;
            const bool done = coop::EncStateComplete(st, b != ~0ull && (b & 1) != 0);
            if (done && !g_eeTx) {
                g_eeTx = true;
                const CoopEncEndEvent e{ g_encEpoch, 1 };
                net::session::SendEvent(NEVT_COOP_ENC_END, e);
                TO1_LOG("[enc-end] our encounter is complete (state %016llX) -> partner told (encounter %u)\n",
                    static_cast<unsigned long long>(st), g_encEpoch);
            }
            if (!g_eeRx) return;
            if (net::session::IsHost()) {
                if (!g_eeLogged) TO1_LOG("[enc-end] host: the client's encounter is complete, ours %s (encounter %u)\n", done ? "too" : "NOT YET - we can't be hurt for 20 s", g_encEpoch);
                g_eeLogged = true;
                return;
            }
            if (!g_eeLogged) {
                g_eeLogged = true;
                TO1_LOG("[enc-end] host's encounter is complete, ours is in state %016llX (encounter %u)\n", static_cast<unsigned long long>(st), g_encEpoch);
            }
            if (st != kEmEncounter) return;                // complete, failed / reset, or not started: nothing to finish
            const EncMode* m = nullptr;
            for (const EncMode& x : kEncModes) if (ENTITY::DOES_EXIST(x.mgr)) { m = &x; break; }
            const coop::EncEndStep due = coop::EncEndStepDue(g_clock - g_eeRxAt);
            if (due >= coop::EncEndStep::KillLeftovers && !(g_eeDone & 1)) {
                g_eeDone |= 1;
                int killed = 0;
                if (m && m->killLeft) {
                    for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                        if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDead(npc) || npc == g_bossDeathNpc) continue;
                        if (g_unclaimedHidden.count(npc)) KillPreKilled(npc, "encounter end");   // parked: dies out of sight
                        else { g_known[npc] = { 0.0f, true }; if (!DeferBossDeath(npc)) ApplyDeath(npc); }   // as the H4 heal
                        ++killed;
                    }
                    if (m->mgr == kSgMgr && !g_sg.applied) {   // siege-complete-success broadcasts only with the safe open
                        const uint64_t r = DC::Call<"get-boolean">(kSgOpened, kSgMgr);
                        if (r == ~0ull || !(r & 1)) { g_sg.applied = true; DC::Call<"send-event">(kSgOpenEvt, kSgMgr); }
                    }
                }
                TO1_LOG("[enc-end] client still in 'encounter 6 s after the host (%s): %d leftover enemy(s) killed (encounter %u)\n",
                    m ? m->name : "no mode manager", killed, g_encEpoch);
            }
            if (due >= coop::EncEndStep::ForceMode && !(g_eeDone & 2)) {
                g_eeDone |= 2;
                if (m && m->how) {
                    const StringId64 ms = static_cast<StringId64>(DC::Call<"get-script-state">(m->mgr));
                    const bool skip = ms == m->success || ms == kStDisabled
                        || (m->mgr == kBossMgr && (g_bossDeathNpc || ms == m->over));   // the Rat King's own ending is running
                    if (!skip && m->how == 1) DC::Call<"send-event">(kHoForceWin, m->mgr);
                    else if (!skip) DC::Call<"force-state-change">(m->mgr, m->success);
                    TO1_LOG("[enc-end] client: %s manager in %016llX -> %s (encounter %u)\n", m->name, static_cast<unsigned long long>(ms),
                        skip ? "already done, left alone" : m->how == 1 ? "force-win event sent" : "forced to its success state", g_encEpoch);
                }
            }
            if (due >= coop::EncEndStep::ForceEncounter && !(g_eeDone & 4)) {
                g_eeDone |= 4;
                DC::Call<"send-event">(kEmComplete, kEmMgr);
                TO1_LOG("[enc-end] client: still in 'encounter 20 s after the host -> 'encounter-complete sent to the encounter manager (encounter %u)\n", g_encEpoch);
            }
        }
    }

    void SendAliveSnapshot()
    {
        static CoopAlivePayload p;
        p.count = 0;
        for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
            if (p.count >= kMaxCoopAlive) break;
            // WHERE can publish before this frame's host damage pass.
            if (g_partnerPreKilled.count(npc)) continue;
            if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDead(npc)) continue;
            const Transform t = LOCATOR::GET_TRANSFORM(npc);
            CoopAliveEntry& e = p.enemies[p.count++];
            e.npc = npc;
            e.pos[0] = t.Position.x; e.pos[1] = t.Position.y; e.pos[2] = t.Position.z;
        }
        // then this round's dead, with no position (an older build skips those): a kill the guest never got (its event expired
        // after 30 s, or went down with the session) is settled by the next list
        if (coop::InNoReturn())
            for (const auto& [npc, k] : g_known) {
                if (p.count >= kMaxCoopAlive) break;
                if (k.dead) p.enemies[p.count++] = { npc, { NAN, NAN, NAN } };
            }
        const size_t body = offsetof(CoopAlivePayload, enemies) + p.count * sizeof(CoopAliveEntry);
        static uint8_t wire[sizeof(uint32_t) + sizeof(CoopAlivePayload)];
        static_assert(sizeof(NetPacketHeader) + sizeof(wire) <= 4096, "alive snapshot with epoch fits");
        std::memcpy(wire, &g_encEpoch, sizeof(uint32_t));
        std::memcpy(wire + sizeof(uint32_t), &p, body);
        net::session::SendCoopAlive(wire, sizeof(uint32_t) + body);
    }

    void OnHostAlive(const uint8_t* data, size_t size)
    {
        if (!EpochOk(data, size, __func__)) return;
        if (size < offsetof(CoopAlivePayload, enemies)) return;
        uint16_t count = 0;
        memcpy(&count, data, sizeof(count));
        if (count > kMaxCoopAlive || size < offsetof(CoopAlivePayload, enemies) + static_cast<size_t>(count) * sizeof(CoopAliveEntry)) return;
        g_alive.enemies.clear();
        g_alive.dead.clear();
        for (uint16_t i = 0; i < count; ++i) {
            CoopAliveEntry e;
            memcpy(&e, data + offsetof(CoopAlivePayload, enemies) + i * sizeof(CoopAliveEntry), sizeof(e));
            if (!e.npc) continue;
            if (SaneNumber(e.pos[0]) && SaneNumber(e.pos[1]) && SaneNumber(e.pos[2]))
                g_alive.enemies[e.npc] = { e.pos[0], e.pos[1], e.pos[2] };
            else if (coop::InNoReturn() && !IsPuppet(e.npc)) {
                g_alive.dead.insert(e.npc);
                if (!ENTITY::DOES_EXIST(e.npc) && !g_known.count(e.npc) && !StoodHere(e.npc) && g_partnerPreKilled.size() < kMaxPreKilled)
                    g_partnerPreKilled.try_emplace(e.npc, g_clock);   // not here yet: it dies as it spawns
            }
        }
        g_alive.have = true;
        g_alive.at = g_clock;
    }

    void NoteShot(uint32_t shooterId)
    {
        if (!shooterId) return;
        g_shots.Push({g_shotGeneration.load(std::memory_order_acquire), shooterId});
    }

    namespace {
        // Host: refresh process id -> enemy name (with the position packets) and send the
        // enemy shots the hook queued since the last tick.
        uint32_t EnemyProcessId(uintptr_t proc)
        {
            return Rd<uint32_t>(proc + 0x94);   // live process from the engine's own lookup
        }

        void RefreshEnemyIds(EnemyRoster& roster)
        {
            // Do not hold the worker's lookup mutex across engine calls or allocation.
            decltype(g_enemyIds) ids;
            g_enemyIdsStale = false;
            const bool isHost = net::session::IsHost();
            if (isHost) {
                const auto& enemies = roster.Get(FEDRA::GET_ALL_ENEMIES);
                ids.reserve(enemies.size());
                for (StringId64 npc : enemies) {
                    if (g_clientOwnedHost.count(npc) != 0) continue;   // client owns its gunfire
                    const uintptr_t proc = static_cast<uintptr_t>(DcManager::LookupObject(npc));
                    const uint32_t id = proc ? EnemyProcessId(proc) : 0;
                    if (id) ids.push_back({ id, npc });
                }
            } else {
                for (StringId64 npc : g_clientOwnedLocal) {            // client-owned enemies replay gunfire on host
                    if (!npc || !ENTITY::DOES_EXIST(npc)) continue;
                    const uintptr_t proc = static_cast<uintptr_t>(DcManager::LookupObject(npc));
                    const uint32_t id = proc ? EnemyProcessId(proc) : 0;
                    if (id) ids.push_back({ id, npc });
                }
            }
            std::lock_guard<std::mutex> lk(g_enemyIdsLock);
            g_enemyIds.swap(ids);
        }

        // the archer boss: his own script loads one of these by how far OUR player is, the copy's knows nothing of the partner
        constexpr uintptr_t kRvaWeaponAmmo = 0xB28;                        // weapon object: the chosen ammo (0 = the gun's first)
        constexpr uint64_t kArrowExplosiveScar = 0x77CC7336B16697E1ull, kArrowScar = 0xAC56A59A7DE944C3ull;

        void FlushEnemyShots()
        {
            EnemyShot shot{};
            for (int i = 0; i < kShotRing && g_shots.Pop(shot); ++i) {
                if (shot.generation != g_shotGeneration.load(std::memory_order_acquire)) continue;
                const uint32_t id = shot.id;
                StringId64 npc = EnemyByProcessId(id);
                if (!npc && g_localBuddySid) {   // our AI companion's shot (was "unmapped"): the partner's copy of it fires too
                    const uintptr_t buddy = static_cast<uintptr_t>(DcManager::LookupObject(g_localBuddySid));
                    if (buddy && EnemyProcessId(buddy) == id) npc = SID("pnr-partner-companion");
                }
                if (npc) {
                    // packed like the wire structs. Unpacked, npc sat at byte 8 while
                    // OnEnemyFire reads it at byte 4, so every enemy shot arrived as "missing".
#pragma pack(push, 1)
                    struct EncFire { uint32_t epoch; NetSid64 npc; uint8_t explosive; };
#pragma pack(pop)
                    static_assert(sizeof(EncFire) == sizeof(uint32_t) + sizeof(NetSid64) + 1, "EncFire wire layout");
                    const uintptr_t bow = net::engine::GetCharacterWeaponGuarded(static_cast<uintptr_t>(DcManager::LookupObject(npc)));
                    const EncFire w{ g_encEpoch, npc, bow && Rd<uint64_t>(bow + kRvaWeaponAmmo) == kArrowExplosiveScar };
                    net::session::SendEvent(NEVT_COOP_ENEMY_FIRE, w);
                }
            }
        }
    }

    namespace {
        // STATUS EFFECTS (NEVT_COOP_ENEMY_STATUS). The PC running an enemy's AI sends its burning / stunned state
        // on change; the other PC shows it on its copy. Burning = npc+0x2AE9 bit7 (Npc_SetOnFire exe+509800, set by the
        // ss-fx-npc-burn script itself); shown with the engine's own entry Character_StartBurnFx exe+520BE0(character,
        // hit location, amount) (attack path exe+498B75; the debug "burn selected npc" exe+5348C0 passes 'legs / 10.0) and
        // ended with npc-put-out-fire. Amount <= 50 gates the script's burn stages by health, so the copy's stages follow the
        // owner's health. Stunned = npc-is-stunned?; flags / seconds left from the hit controller (npc-stun exe+64C570:
        // [npc+0x1BC8]->vt+0x68, +0x890 flags, +0x738 end tick on the NPC clock [npc+0xD0]+0x10), replayed with npc-stun.
        // A copy that caught fire here asks the owner to ignite the real one; copies take no burn damage (hk_PostAttack).
        constexpr float kStatusInterval = 0.1f;
        constexpr uint64_t kSidBurnLegs = 0x24B477ADA208116Cull;   // SID("legs"), the attack path's default burn location
        float g_statusAccum = 0.0f;
        uint16_t g_statusSeq = 0;
        std::unordered_map<StringId64, coop::EnemyStatusTx> g_statusTx;        // owned enemies: bits last sent
        std::unordered_set<StringId64> g_statusAsked;              // copies: an ignite request is out for this burn
        struct StatusRx { uint16_t seq = 0; uint8_t bits = 0; int64_t mirrorEnd = 0; bool received = false; };
        std::unordered_map<StringId64, StatusRx> g_statusRx;       // copies: the owner's newest state
        std::unordered_map<StringId64, float> g_flNext;            // copies: next flashlight fix allowed (g_clock)
        std::unordered_set<StringId64> g_flSpawned;               // copies: 'spawn-flashlight sent once

        bool OwnedHere(StringId64 npc)
        {
            return net::session::IsHost() ? g_clientOwnedHost.count(npc) == 0 : g_clientOwnedLocal.count(npc) != 0;
        }

        bool OnFireAt(uintptr_t proc) { return proc && (Rd<uint8_t>(proc + 0x2AE9) & 0x80) != 0; }

        // ENEMY FLASHLIGHTS. g_FlashlightTable exe+40D7910 (32 x 0xD0): +0x00 light handle {ref, +0x08 pid}, +0x10 bit1 =
        // on (Flashlight_SetOn exe+AAF760, player-flashlight-on? exe+AAD660). The light's owner handle (light +0x190 / +0x198)
        // resolves to character->vt[0x1650](): the object Npc_HandleEvent exe+4934E0 hands Flashlight_SetOn for 'turn-on-flashlight /
        // 'turn-off-flashlight (exe+4948BB / exe+497777), so those two events switch an enemy copy's own light.
        struct LightOwner { uintptr_t owner; bool on; };
        int ReadLightOwners(LightOwner (&out)[32])
        {
            static uint8_t tbl[32 * 0xD0];
            if (!SafeRW(g_base + 0x40D7910, tbl, sizeof tbl, false)) return 0;
            int n = 0;
            for (int i = 0; i < 32; ++i) {
                const uint8_t* e = tbl + i * 0xD0;
                uintptr_t ref = 0; uint32_t pid = 0;
                std::memcpy(&ref, e, sizeof ref); std::memcpy(&pid, e + 8, sizeof pid);
                const uintptr_t light = (ref && pid) ? Rd<uintptr_t>(ref + 8) : 0;
                if (!light || Rd<uint32_t>(light + 0x94) != pid) continue;
                const uintptr_t oref = Rd<uintptr_t>(light + 0x190);
                const uint32_t opid = Rd<uint32_t>(light + 0x198);
                const uintptr_t owner = (oref && opid) ? Rd<uintptr_t>(oref + 8) : 0;
                if (!owner || Rd<uint32_t>(owner + 0x94) != opid) continue;
                out[n++] = { owner, (e[0x10] & 2) != 0 };
            }
            return n;
        }
        // -1 = no light, 0 = off, 1 = on
        int FlashlightOf(uintptr_t proc, const LightOwner* lights, int n)
        {
            using GetLightFn = uintptr_t(__fastcall*)(uintptr_t);
            if (!n || !San(proc)) return -1;
            uintptr_t key = 0;
            const uintptr_t vt = Rd<uintptr_t>(proc);              // loads through Rd, clang's __try covers calls only
            const GetLightFn get = vt ? reinterpret_cast<GetLightFn>(Rd<uintptr_t>(vt + 0x1650)) : nullptr;
            if (!get) return -1;
            __try { key = get(proc); }   // a virtual CALL into the engine
            __except (EXCEPTION_EXECUTE_HANDLER) { return -1; }
            if (!key) return -1;
            for (int i = 0; i < n; ++i) if (lights[i].owner == key) return lights[i].on ? 1 : 0;
            return -1;
        }

        bool RxStatus(StringId64 npc, uint8_t bit)
        {
            const auto it = g_statusRx.find(npc);
            return it != g_statusRx.end() && (it->second.bits & bit) != 0;
        }
        bool RxBurning(StringId64 npc) { return RxStatus(npc, coop::kCoopStatusBurning); }

        // [npc+0x1BC8]->vt+0x68 = the hit controller (as dc npc-stun exe+64C570 gets it). Game memory through Rd / SafeRW:
        // clang's __try covers only the CALL (safe-mem.hpp), the old raw loads inside it were unguarded
        uintptr_t HitCtrlOf(uintptr_t proc)
        {
            using CtrlFn = uintptr_t(__fastcall*)(uintptr_t);
            const uintptr_t set = San(proc) ? Rd<uintptr_t>(proc + 0x1BC8) : 0;
            const uintptr_t vt = set ? Rd<uintptr_t>(set) : 0;
            const CtrlFn get = vt ? reinterpret_cast<CtrlFn>(Rd<uintptr_t>(vt + 0x68)) : nullptr;
            if (!get) return 0;
            __try { return get(set); }                              // a virtual CALL into the engine
            __except (EXCEPTION_EXECUTE_HANDLER) { return 0; }
        }

        bool ReadStun(uintptr_t proc, uint32_t& flags, float& left)
        {
            const uintptr_t ctrl = HitCtrlOf(proc), clock = ctrl ? Rd<uintptr_t>(proc + 0xD0) : 0;
            uint32_t f = 0;
            int64_t end = 0, now = 0;
            if (!San(ctrl) || !San(clock) || !SafeRW(ctrl + 0x890, &f, sizeof f, false) || !SafeRW(ctrl + 0x738, &end, sizeof end, false)
                || !SafeRW(clock + 0x10, &now, sizeof now, false)) return false;
            flags = f;
            // a stun with no timer keeps +0x738 at 0x7000000000000000 (exe+601433 / exe+606B4D load exe+2DCAFF8), which read
            // as ~6.26e6 s minus the NPC clock: send it as 0 = untimed (StunCopySecs gives the copy kStunCopyUntimedSecs either way)
            left = end >= 0x7000000000000000ll ? 0.0f : static_cast<float>(end - now) * 7.7610216e-13f;  // ticks -> s (exe+605D50 stores s * 1.2884902e12)
            return true;
        }

        // end our copy's stun now: its end tick goes to the past, so the hit controller's own update (exe+607480 = vt+0x48:
        // npc-is-stunned, +0x70 == 1, clock > +0x738, +0x5C != 8 -> stun-over E79E4D608E807965) ends it next frame, as a timed stun ends
        bool EndStunAt(uintptr_t proc)
        {
            const uintptr_t ctrl = HitCtrlOf(proc), clock = ctrl ? Rd<uintptr_t>(proc + 0xD0) : 0;   // Rd / Wr (see HitCtrlOf)
            int64_t now = 0;
            return San(ctrl) && San(clock) && SafeRW(clock + 0x10, &now, sizeof now, false) && Wr<int64_t>(ctrl + 0x738, now - 1);
        }

        // the hit reaction this enemy played last: controller, row (+0x758, first field its id, +0x25 layer: 0 = full body), start tick, clock
        struct LastReaction { uintptr_t ctrl = 0; uint64_t id = 0; uint8_t layer = 0; int64_t at = 0, now = 0; };
        bool ReadLastReaction(uintptr_t proc, LastReaction& r)
        {
            r.ctrl = HitCtrlOf(proc);
            const uintptr_t clock = r.ctrl ? Rd<uintptr_t>(proc + 0xD0) : 0, row = San(r.ctrl) ? Rd<uintptr_t>(r.ctrl + 0x758) : 0;
            return San(row) && San(clock) && SafeRW(row, &r.id, sizeof r.id, false) && SafeRW(row + 0x25, &r.layer, sizeof r.layer, false)
                && SafeRW(r.ctrl + 0x720, &r.at, sizeof r.at, false) && SafeRW(clock + 0x10, &r.now, sizeof r.now, false);
        }

        // make room for a relayed hit's own reaction (FlinchOfSameShot): the engine's own reset value (exe+605F30)
        bool ClearFlinchOfSameShot(uintptr_t proc)
        {
            constexpr uint64_t never = 0xC000000000000000ull;
            LastReaction r;
            return ReadLastReaction(proc, r) && coop::FlinchOfSameShot(r.now, r.at, r.layer)
                && Wr<uint64_t>(r.ctrl + 0x720, never) && Wr<uint64_t>(r.ctrl + 0x708, never);
        }

        bool ReactingFullBody(StringId64 npc) { return DC::Call<"npc-is-full-body-hit-reaction-playing?">(npc, 0ull) == 1; }   // stun, knee drop, stagger, knock-down

        std::atomic<uint64_t> g_ourThrowHit{ 0 };                    // coop::ThrowHitFresh

        bool StartBurnAt(uintptr_t proc)
        {
            using StartBurnFn = void(__fastcall*)(uintptr_t, uint64_t, float);
            const StartBurnFn start = GameFn<StartBurnFn>(0x520BE0);
            if (!San(proc)) return false;
            __try { start(proc, kSidBurnLegs, 10.0f); return true; }   // spawns (or re-ignites) the burn script on it
            __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
        }

        void SendStatus(StringId64 npc, uint8_t bits, uint32_t stunFlags, float stunLeft)
        {
            const CoopEnemyStatusEvent e{ g_encEpoch, npc, ++g_statusSeq, bits, stunFlags, stunLeft };
            net::session::SendEvent(NEVT_COOP_ENEMY_STATUS, e);
        }

        // our copy shows the owner's flashlight (nothing heard from the owner = off: it sends on change only)
        void DriveEnemyFlashlight(StringId64 npc, uintptr_t proc, const LightOwner* lights, int n)
        {
            const auto rx = g_statusRx.find(npc);
            const bool want = rx != g_statusRx.end() && (rx->second.bits & coop::kCoopStatusFlashlight) != 0;
            const int have = FlashlightOf(proc, lights, n);
            const uint8_t act = coop::DecideEnemyLight(want, have, g_flSpawned.count(npc) != 0);
            if (!act) return;
            float& next = g_flNext[npc];
            if (g_clock < next) return;
            next = g_clock + 1.0f;                                  // an event the copy ignores is not repeated every tick
            if (act & coop::kEnemyLightSpawn) { g_flSpawned.insert(npc); net::engine::SendSpawnFlashlight(npc, proc); }
            if (act & coop::kEnemyLightOn) DC::Call<"send-event">(SID("turn-on-flashlight"), npc);
            if (act & coop::kEnemyLightOff) DC::Call<"send-event">(SID("turn-off-flashlight"), npc);
        }

        void TickStatus(float dt, EnemyRoster& roster)
        {
            g_statusAccum += dt;
            if (g_statusAccum < kStatusInterval || !g_encEpoch) return;
            g_statusAccum = 0.0f;
            LightOwner lights[32];                                  // every live flashlight, read once per pass
            const int nLights = ReadLightOwners(lights);
            for (StringId64 npc : roster.Get(FEDRA::GET_ALL_ENEMIES)) {
                if (!npc || IsPuppet(npc)) continue;
                const uintptr_t proc = static_cast<uintptr_t>(DcManager::LookupObject(npc));
                if (!proc) continue;
                const bool burning = OnFireAt(proc);
                if (!OwnedHere(npc)) {                              // a copy: it caught fire here, the owner says it does not burn
                    if (!burning) g_statusAsked.erase(npc);
                    else if (!RxBurning(npc) && g_statusAsked.insert(npc).second) {
                        SendStatus(npc, coop::kCoopStatusRequest | coop::kCoopStatusBurning, 0, 0.0f);
                        TO1_LOG("[status] copy %016llX caught fire here: asking its owner to ignite it\n", static_cast<unsigned long long>(npc));
                    }
                    // our bottle / brick stunned the copy; the one thrown again on the owner's PC can miss the real enemy. Asked once per throw.
                    uint64_t thrown = g_ourThrowHit.load(std::memory_order_relaxed);
                    uint32_t flags = 0;
                    float left = 0.0f;
                    if (coop::ThrowHitFresh(thrown, EnemyProcessId(proc), static_cast<uint32_t>(GetTickCount64()))
                        && DC::Call<"npc-is-stunned?">(npc) == 1 && ReadStun(proc, flags, left)
                        && g_ourThrowHit.compare_exchange_strong(thrown, 0) && !RxStatus(npc, coop::kCoopStatusStunned)) {
                        SendStatus(npc, coop::kCoopStatusRequest | coop::kCoopStatusStunned, flags, left > 0.0f ? left : 1.5f);
                        TO1_LOG("[status] our throw stunned copy %016llX: asking its owner to stun it\n", static_cast<unsigned long long>(npc));
                    }
                    DriveEnemyFlashlight(npc, proc, lights, nLights);
                    continue;
                }
                uint8_t bits = burning ? coop::kCoopStatusBurning : 0;
                uint32_t stunFlags = 0;
                float stunLeft = 0.0f;
                if (DC::Call<"npc-is-stunned?">(npc) == 1 && ReadStun(proc, stunFlags, stunLeft)) bits |= coop::kCoopStatusStunned;
                if (FlashlightOf(proc, lights, nLights) > 0) bits |= coop::kCoopStatusFlashlight;
                if (!net::session::IsHost() && WeaponInHand(npc)) bits |= coop::kCoopStatusArmed;
                if (!net::session::IsHost() && ReactingFullBody(npc)) bits |= coop::kCoopStatusReacting;
                const auto it = g_statusTx.find(npc);
                if (!bits && it == g_statusTx.end()) continue;
                if (!g_statusTx[npc].Due(bits, stunLeft, g_clock)) continue;
                SendStatus(npc, bits, stunFlags, stunLeft);
            }
        }

        // GORE (NEVT_COOP_GORE). character+0x1A40 = 14 areas {u16 piece mask, u16 level (3 = severed)} + 16 piece SIDs
        // at +0x1A78 (dc character-get-gore-damage-level exe+3B83E0 / -in-damage-area exe+3B84F0). Gore lands on the PC whose shot
        // hit, which is not always the AI owner, so both PCs send every enemy's pieces the other may lack and the receiver adds each
        // missing one with the script native spawn-gore-piece (exe+3B88A0 -> Gore_SpawnPiece exe+3C1C90 -> Gore_Apply exe+3BE960:
        // merge, look parts, wound masks, severed joints exe+3C0DE0, the flying limb; arg 4 #t = the look diff at once, as
        // Infected_MakeLegless exe+598BE0 does). The engine refuses what this character cannot take (level 3 needs char+0x9FE bit0
        // = no 'no-dismemberment tag; a piece missing from the copy's look is skipped). Infected limb state npc+0x4B40 (1 = legless)
        // follows with infected-make-legless(npc, no leg pieces) (exe+62EA40: the fall to the crawl; the pieces come as gore). The
        // AI owner also sends its corpse's ragdoll body 0 rest point once, for move-ragdoll-to-position exe+2043A20 on the copy.
        constexpr float kGoreInterval = 0.1f;
        constexpr float kGoreRestDelay = 4.0f;             // s after the death: the owner's ragdoll has come to rest
        struct GoreSeen { uint64_t sid[coop::kGoreKnownMax]; uint8_t n; uint8_t limb; bool restSent; float deadAt; uint8_t armor; bool armorInit; uint8_t never; bool again; };   // armour pieces off, never worn; again = send all once more
        std::unordered_map<StringId64, GoreSeen> g_gore;  // per enemy: pieces both PCs know of (sent or received)
        float g_goreAccum = 0.0f;
        // severed pieces caught at Gore_Apply exe+3BE960 (net-hooks, any thread; GoreSevereSlots: a severed limb's piece
        // leaves the state in that same call), drained by TickGore. Plus the thread that spawns a severed piece in OnEnemyGore.
        // Each worker publishes a complete record. Never overwrite a consumer's slot.
        struct GoreSevHit { uint32_t pid; uint64_t sid; };   // pid, was the address: up to 0.1 s to the drain, and a kill moves bodies in memory
        struct GoreSevNote { GoreSevHit hit; uint32_t generation; };
        constexpr uint32_t kGoreSevRing = 32;
        coop::audio::VoxQueue<kGoreSevRing, GoreSevNote> g_goreSev;
        std::atomic<uint32_t> g_goreGeneration{1};
        std::atomic<uint32_t> g_goreSevereTid{ 0 };

        void ClearGore() {
            g_gore.clear();
            g_goreAccum = 0.0f;
            g_goreGeneration.fetch_add(1, std::memory_order_acq_rel);
            g_goreSev.Discard();
        }

        GoreSeen* GoreOf(StringId64 npc)
        {
            const auto it = g_gore.find(npc);
            if (it != g_gore.end()) return &it->second;
            if (g_gore.size() >= 512) return nullptr;      // bound: a wave is far smaller
            return &g_gore.emplace(npc, GoreSeen{}).first->second;
        }

        bool ReadGore(uintptr_t proc, uint64_t (&pieces)[kCoopGoreMaxPieces], uint8_t (&levels)[14], uint16_t* sevSlots = nullptr)
        {
            uint8_t raw[0xB8];
            if (!SafeRW(proc + 0x1A40, raw, sizeof raw, false)) return false;
            for (int i = 0; i < 14; ++i) levels[i] = raw[i * 4 + 2];
            std::memcpy(pieces, raw + 0x38, sizeof pieces);
            if (sevSlots) *sevSlots = coop::GoreSevereSlots(raw);
            return true;
        }

        // a character's gore list for the event: its state's pieces (severed bit from the state) + the ring's severed pieces
        // of it; learns the keys (GoreKeys) and returns how many were new. false = state unreadable.
        bool BuildGore(uintptr_t proc, GoreSeen& s, CoopGoreEvent& e, const GoreSevHit* sev, int nSev, int& fresh)
        {
            uint64_t pieces[kCoopGoreMaxPieces], list[kCoopGoreMaxPieces] = {};
            uint16_t sevSlots = 0, sevBits = 0;
            if (!ReadGore(proc, pieces, e.level, &sevSlots)) return false;
            int cnt = 0;
            for (int k = 0; k < kCoopGoreMaxPieces; ++k) {
                if (!pieces[k]) continue;
                if ((sevSlots >> k) & 1) sevBits |= static_cast<uint16_t>(1u << cnt);
                list[cnt++] = pieces[k];
            }
            for (int j = 0; j < nSev; ++j) {
                if (sev[j].pid != EnemyProcessId(proc) || !sev[j].sid) continue;
                int i = 0;
                while (i < cnt && list[i] != sev[j].sid) ++i;
                if (i == cnt) { if (cnt >= kCoopGoreMaxPieces) continue; list[cnt++] = sev[j].sid; }
                sevBits |= static_cast<uint16_t>(1u << i);
            }
            uint64_t keys[2 * kCoopGoreMaxPieces];
            fresh = coop::GoreLearn(s.sid, s.n, keys, coop::GoreKeys(list, cnt, sevBits, keys));
            for (int i = 0; i < cnt; ++i) e.piece[i] = list[i];
            e.count = static_cast<uint8_t>(cnt);
            e.severe = sevBits;
            return true;
        }

        // Ragdoll composite obj+0x898: +0x14 body count, +0x60 bodies (0x110 each); exe+1C0CE30(body, out) = a body's world position
        // (the getter move-ragdoll-to-position itself uses; it returns out).
        bool RagdollBody0(uintptr_t proc, float (&out)[3])
        {
            using BodyPosFn = float*(__fastcall*)(uintptr_t, float*);
            const uintptr_t comp = proc ? Rd<uintptr_t>(proc + 0x898) : 0;
            const uintptr_t bodies = comp ? Rd<uintptr_t>(comp + 0x60) : 0;
            if (!bodies || Rd<uint32_t>(comp + 0x14) == 0) return false;
            alignas(16) float p[8] = {};
            __try { GameFn<BodyPosFn>(0x1C0CE30)(bodies, p); }
            __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
            for (int i = 0; i < 3; ++i) if (!(p[i] > -1.0e6f && p[i] < 1.0e6f)) return false;   // also NaN
            out[0] = p[0]; out[1] = p[1]; out[2] = p[2];
            return true;
        }

        // HELMETS / ARMOUR. npc+0x31B0 = armour manager {vtable, +0x08 count, +0x10 entries of {config*, float hp}}. A piece
        // comes off when a hit's damage uses up its hp (exe+3A6D40), so never on the PC that only gets the health of a hit. Bit i = piece i is
        // off (hp 0). config+0x70 != 0 = armour that loses parts by enemy health instead: left alone.
        constexpr uintptr_t kRvaNpcClassId = 0x3DA8898, kRvaArmorKnockOff = 0x483CE0;   // (manager, npc, attack or 0, piece, 0, 1), as for a blast (exe+4840D0)
        constexpr uintptr_t kRvaArmorWorn = 0x483B10;   // (manager, entry): the blast asks this before it knocks a piece off
        uint8_t ArmorOff(uintptr_t proc, uint8_t knock = 0)
        {
            const uintptr_t mgr = IsOfClass(proc, kRvaNpcClassId) ? Rd<uintptr_t>(proc + 0x31B0) : 0;
            const uintptr_t ent = mgr ? Rd<uintptr_t>(mgr + 0x10) : 0;
            const int n = ent ? (std::min)(Rd<int32_t>(mgr + 8), kCoopGoreArmorMax) : 0;
            uint8_t off = 0;
            for (int i = 0; i < n; ++i) {
                const uintptr_t config = Rd<uintptr_t>(ent + 0x10 * i);
                float hp = 0.0f;
                if (!config || Rd<uint8_t>(config + 0x70) != 0 || !SafeRW(ent + 0x10 * i + 8, &hp, sizeof hp, false)) continue;
                if (hp > 0.0f && ((knock >> i) & 1) && Rd<uintptr_t>(Rd<uintptr_t>(mgr) + 0x38) == g_base + kRvaArmorKnockOff
                    && GameFn<bool(__fastcall*)(uintptr_t, uintptr_t)>(kRvaArmorWorn)(mgr, ent + 0x10 * i)) {
                    GameFn<void(__fastcall*)(uintptr_t, uintptr_t, uintptr_t, int, uint8_t, uint8_t)>(kRvaArmorKnockOff)(mgr, proc, 0, i, 0, 1);
                    hp = 0.0f;
                }
                if (!(hp > 0.0f)) off |= static_cast<uint8_t>(1u << i);
            }
            return off;
        }

        void TickGore(float dt)
        {
            g_goreAccum += dt;
            if (g_goreAccum < kGoreInterval || !g_encEpoch) return;
            g_goreAccum = 0.0f;
            GoreSevHit sev[kGoreSevRing];                           // drain the Gore_Apply ring
            int nSev = 0;
            const uint32_t generation = g_goreGeneration.load(std::memory_order_acquire);
            GoreSevNote sn{};
            for (uint32_t i = 0; i < kGoreSevRing && g_goreSev.Pop(sn); ++i)
                if (sn.generation == generation) sev[nSev++] = sn.hit;
            for (const auto& [npc, known] : g_known) {            // every enemy seen this encounter, the dead too
                if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc)) continue;
                const uintptr_t proc = static_cast<uintptr_t>(DcManager::LookupObject(npc));
                if (!proc || !IsOfClass(proc, kRvaCharacterClassId)) continue;
                CoopGoreEvent e{};
                GoreSeen* s = GoreOf(npc);
                int fresh = 0;
                if (!s || !BuildGore(proc, *s, e, sev, nSev, fresh)) continue;   // severed bits / pieces
                const uint8_t limb = IsOfClass(proc, kRvaInfectedClassId) ? static_cast<uint8_t>(Rd<int32_t>(proc + 0x4B40)) : 0;
                bool rest = false;
                if (known.dead && !s->restSent && OwnedHere(npc)) {
                    if (s->deadAt == 0.0f) s->deadAt = g_clock;
                    else if (g_clock - s->deadAt >= kGoreRestDelay) {
                        s->restSent = true;                     // one try: a corpse that never rests stays as it lies on the copy
                        rest = IsRagdolling(npc) && RagdollBody0(proc, e.rest);
                    }
                }
                const uint8_t off = ArmorOff(proc);
                if (!s->armorInit) { s->never = off & ~s->armor; s->armor |= off; s->armorInit = true; }   // what it never wore
                const uint8_t armor = off & ~(s->again ? s->never : s->armor);
                s->armor |= off;
                if (s->again) {                             // the partner may lack it: severed pieces have left the state, our list still has them
                    s->again = false;
                    if (known.dead) continue;
                    for (int i = 0; i < s->n && e.count < kCoopGoreMaxPieces; ++i) {
                        if (!coop::GoreKnows(s->sid, s->n, ~s->sid[i])) continue;
                        int k = 0;
                        while (k < e.count && e.piece[k] != s->sid[i] && e.piece[k] != ~s->sid[i]) ++k;
                        if (k < e.count) continue;
                        // each severed piece stands in the list as itself and as ~itself, itself first (GoreKeys)
                        e.severe |= static_cast<uint16_t>(1u << e.count);
                        e.piece[e.count++] = s->sid[i];
                    }
                    if (!e.count && !limb && !armor) continue;
                }
                else if (!fresh && limb <= s->limb && !rest && !armor) continue;
                if (limb > s->limb) s->limb = limb;
                e.encEpoch = g_encEpoch;
                e.npc = npc;
                e.limb = limb;
                e.flags = static_cast<uint8_t>((rest ? kCoopGoreRest : 0) | armor << kCoopGoreArmorShift);
                net::session::SendEventRaw(NEVT_COOP_GORE, &e, static_cast<uint8_t>(CoopGoreWireSize(e.count)));
            }
            // our own player's gore once it is dead (player gore is death-only; NetPlayer::Respawn kills the partner's copy
            // and spawns a new process, so gore put on the copy never outlives this death). The other PC applies it to our copy.
            const StringId64 me = SID("player");
            if (ENTITY::DOES_EXIST(me) && DC::Call<"player-already-dead?">() != 0) {
                const uintptr_t proc = static_cast<uintptr_t>(DcManager::LookupObject(me));
                CoopGoreEvent e{};
                GoreSeen* s = GoreOf(me);
                int fresh = 0;
                if (proc && s && IsOfClass(proc, kRvaCharacterClassId) && BuildGore(proc, *s, e, sev, nSev, fresh) && fresh) {
                    e.encEpoch = g_encEpoch;
                    e.flags = kCoopGorePlayer;
                    net::session::SendEventRaw(NEVT_COOP_GORE, &e, static_cast<uint8_t>(CoopGoreWireSize(e.count)));
                }
            }
        }

        // Log only: how long an enemy stands on OUR screen in the 2.5 s after it changed sides, whatever moves it. Every hand-over comes through StatusRoleChanged
        struct Stand {
            StringId64 npc = 0;
            bool  here = false;                            // its AI runs on this PC now
            float at = 0.0f, lastAt = 0.0f, speed = 0.0f, last[3] = {}, since = -1.0f, longest = 0.0f, from = 0.0f;
            uint64_t skill = 0, state = 0;                 // what its AI did in the longest stand
            bool  held = false;                            // the partner's grab stream held it in it
        };
        std::vector<Stand> g_stands;
        void StandStart(StringId64 npc)
        {
            const uintptr_t o = ENTITY::DOES_EXIST(npc) ? static_cast<uintptr_t>(DcManager::LookupObject(npc)) : 0;
            if (!o) return;
            Stand s{ npc, OwnedHere(npc), g_clock, g_clock };
            const auto f = g_followers.find(npc);
            if (!s.here) s.speed = std::hypot(Rd<float>(o + 0x1DA0), Rd<float>(o + 0x1DA8));
            else if (f != g_followers.end()) s.speed = f->second.runAt == g_clock ? f->second.runSpeed : f->second.hostSpeed;
            const Vector3 p = LOCATOR::GET_TRANSFORM(npc).Position;
            s.last[0] = p.x; s.last[1] = p.y; s.last[2] = p.z;
            std::erase_if(g_stands, [npc](const Stand& e) { return e.npc == npc; });
            g_stands.push_back(s);
        }
        void TickStands()
        {
            std::erase_if(g_stands, [](Stand& s) {
                const uintptr_t o = ENTITY::DOES_EXIST(s.npc) && !IsDead(s.npc) ? static_cast<uintptr_t>(DcManager::LookupObject(s.npc)) : 0;
                if (!o) return true;
                if (g_clock - s.lastAt < 0.1f) return false;
                const Vector3 p = LOCATOR::GET_TRANSFORM(s.npc).Position;
                const float v = std::hypot(p.x - s.last[0], p.z - s.last[2]) / (g_clock - s.lastAt);
                if (v >= (std::max)(0.5f, s.speed * 0.3f)) s.since = -1.0f;   // a run that became a slow walk counts too
                else {
                    if (s.since < 0.0f) s.since = s.lastAt;
                    if (g_clock - s.since > s.longest) {
                        s.longest = g_clock - s.since;
                        s.from = s.since - s.at;
                        s.held = s.npc == g_rvNpc;
                        const uintptr_t sk = s.here ? Rd<uintptr_t>(o + 0x3080) : 0;
                        s.skill = Rd<uint64_t>(sk + 0x78);
                        s.state = Rd<uint64_t>(Rd<uintptr_t>(Rd<uintptr_t>(sk + 0x18) + 0x10) + 0x10);
                    }
                }
                s.last[0] = p.x; s.last[1] = p.y; s.last[2] = p.z;
                s.lastAt = g_clock;
                if (g_clock - s.at < 2.5f) return false;
                static int s_logs = 0;
                if (++s_logs <= 2000)
                    TO1_LOG("[stand] %016llX now runs on %s: %.1f m/s before, longest stand %.2f s from %.2f s on, skill %016llX state %016llX%s\n",
                        static_cast<unsigned long long>(s.npc), s.here ? "this PC" : "the other PC", s.speed, s.longest, s.from,
                        static_cast<unsigned long long>(s.skill), static_cast<unsigned long long>(s.state), s.held ? ", held by the partner's grab" : "");
                return true;
            });
        }

        void StatusRoleChanged(StringId64 npc)
        {
            StandStart(npc);
            if (OwnedHere(npc)) { g_rxWeapon.erase(npc); g_hostEnemyWeapon.erase(npc); }   // the weapon of the turn before
            // Force an initial snapshot (including zero) on taking authority.
            // Preserve sequence history so old retries cannot resurrect effects.
            auto& tx = g_statusTx[npc];
            g_statusAsked.erase(npc);
            if (g_statusRx.count(npc) || g_statusRx.size() < 512) {
                auto& rx = g_statusRx[npc];
                if (!OwnedHere(npc)) rx.bits = coop::HandoffStatus(tx.bits, rx.bits);
                rx.mirrorEnd = 0;
            }
            tx = { 0xff, 0.f };
        }

        void ClearStatus()
        {
            g_statusTx.clear();
            g_statusAsked.clear();
            g_statusRx.clear();
            g_flNext.clear();
            g_flSpawned.clear();
            g_statusAccum = 0.0f;
            ClearGore();
        }

        // ---- the game's own rescue, on the PC of the player who is held
        uint64_t g_ourMove = 0;                 // our player's melee move and since when (TickLocalGrab)
        float    g_ourMoveAt = 0.0f;
        int      g_saveRow = -1;                // the rescue that fits it (downed::anim::kSaves), -1 = none
        float    g_saveAp[4] = {};              // its anchor: x, y, z, yaw
        // ---- on the PC of the one who rescues: what the last pose packet of the grab offered
        uint32_t g_rvSave = 0, g_rvSeq = 0;     // and that packet's number
        float    g_rvAp[4] = {};
        StringId64 LivePartnerCopy();

        // Which of the game's own rescues fits the move our player is in: its two moves and the three clips must be here, each on the body that plays it.
        int SaveFor(uint64_t move, StringId64 npc)
        {
            const int row = downed::anim::SaveRow(move);
            const StringId64 him = LivePartnerCopy();
            if (row < 0 || !npc || !him || !downed::anim::SavesHere()) return -1;
            const auto& s = downed::anim::kSaves[row];
            const auto here = [](uint64_t id) { const auto p = reinterpret_cast<uintptr_t>(DcManager::Lookup(id)); return p && Rd<uint64_t>(p) == id; };
            const auto has = [](StringId64 who, const downed::anim::Clip& c) { return downed::anim::ClipOk(floatFromUint64(DC::Call<"get-animation-duration">(who, c.sid)), c.secs); };
            const bool moves = here(s.foe) && here(s.victim), ours = has(SID("player"), s.held), its = has(npc, s.enemy), his = has(him, s.main);
            static int s_logs = 0;
            if (++s_logs <= 200) TO1_LOG("[pull] the game's own rescue %d fits: moves %d, clips on us %d, on the enemy %d, on the partner's copy %d\n", row + 1, moves, ours, its, his);
            return moves && ours && its && his ? row : -1;
        }

        // its anchor right now: in the open where the enemy stands, else that of our own move (it leans on the wall)
        bool SaveAnchor(const downed::anim::Save& s, StringId64 npc)
        {
            const Transform t = LOCATOR::GET_TRANSFORM(npc);
            downed::anim::Ap ap{ t.Position.x, t.Position.y, t.Position.z, downed::anim::YawOf(t.Rotation.x, t.Rotation.y, t.Rotation.z, t.Rotation.w) };
            if (s.wall && (!downed::anim::ReadFrame(DC::Call<"get-player-ap-ref">(), ap)
                || !(std::hypot(ap.x - t.Position.x, ap.y - t.Position.y, ap.z - t.Position.z) < 1.5f))) return false;
            g_saveAp[0] = ap.x; g_saveAp[1] = ap.y; g_saveAp[2] = ap.z; g_saveAp[3] = ap.yaw;
            return true;
        }

        // the enemy leaves the struggle, or a wait of `in` seconds, before our player begins to lose it
        bool SaveInTime(const downed::anim::Save& s, float in) { return g_clock - g_ourMoveAt + in + downed::anim::kSaveSpare < s.loseS; }

        // behind the joints of a grab's pose: the rescue the partner can start now, or that it runs. Answers the words added
        int AddSaveOffer(CoopVictimPosePayload& pkt, StringId64 npc)
        {
            using namespace downed::anim;
            uint32_t word = 0;
            if (g_pulled.him && npc == g_pulled.npc) word = static_cast<uint32_t>(g_pulled.save - kSaves + 1) | kSaveRuns;
            else if (!g_pulled.off && g_saveRow >= 0 && npc == g_localGrabNpc && (g_pulled.save || (SaveInTime(kSaves[g_saveRow], kSaves[g_saveRow].intro.secs) && PLAYER::GET_HEALTH() >= kSaveHealth))
                && SaveAnchor(kSaves[g_saveRow], npc)) word = static_cast<uint32_t>(g_saveRow + 1);
            if (!word || pkt.count + kSaveWords > kCoopPoseJoints) return 0;
            memcpy(&pkt.q[pkt.count], g_saveAp, sizeof g_saveAp);
            pkt.q[pkt.count + 4] = word;
            return kSaveWords;
        }

        // The enemy leaves the running move and may not start a new one for a moment (not SetEnemyMeleeBlocked: TickRemoteBuddy gives those back every
        // 0.1 s). Our player stays in the move alone, and the game's own event for that plays his recovery (exe+EF5260). TickPulled does the rest.
        void LetGo(StringId64 npc)
        {
            EndPulled();
            if (ENTITY::DOES_EXIST(npc) && !IsDead(npc)) DC::Call<"npc-disable-melee">(npc);
            g_pulled = { npc, g_clock };
            g_pulled.off = true;
        }

        // our player is in a struggle with it that he can still win, and our own companion is not rescuing him already (the game's own lock)
        bool HeldBy(StringId64 npc)
        {
            return npc == g_localGrabNpc && downed::SelfState() == downed::State::Up && downed::Struggle(downed::EnemyMoveFlags()) && DC::Call<"npc-in-melee-with-player?">(npc) == 1
                && DC::Call<"fact-bool">(SID("player"), SID("buddy-struggle-save-active"), 0ull) != 1;
        }

        // save, left: the game's own rescue he has begun (its row + 1, above it the number of the last pose he saw; 0 = none) and how long he still steps in.
        // shortcut: a request can come up to 30 s late (kEventExpireStateSeconds); it only ever frees us from this very enemy, and a late one is a short pull.
        void PulledOff(StringId64 npc, uint32_t save, float left)
        {
            const unsigned long long id = static_cast<unsigned long long>(npc), f = static_cast<unsigned long long>(downed::EnemyMoveFlags());
            if (npc == g_pulled.npc || !HeldBy(npc)) {
                TO1_LOG("[pull] too late or no struggle: %016llX (move flags %llX)\n", id, f);
                return;
            }
            const bool fresh = ((g_vpSeq - (save >> 8)) & 0xFFFFFFu) < 15;   // 20 to 29 go out a second: else his pose is over 0.5 to 0.75 s old, his own part is over
            save &= 0xFF;
            if (save && fresh && g_saveRow == static_cast<int>(save) - 1) {
                const auto& s = downed::anim::kSaves[g_saveRow];
                int ping = 0;
                for (NetPlayer& p : NetPlayers::Remotes()) if (p.spawned) ping = p.PingMs();
                const float wait = downed::anim::SaveWait(s, left, ping);
                if (SaveInTime(s, wait)) {
                    EndPulled();
                    g_pulled = { npc, g_clock + wait, &s };
                    TO1_LOG("[pull] the partner comes for %016llX: the game's own rescue %u in %.2f s (ping %d)\n", id, save, wait, ping);
                    return;
                }
            }
            LetGo(npc);
            TO1_LOG("[pull] the partner pulls %016llX off us (move flags %llX, rescue %u)\n", id, f, save);
        }

        // Both halves in one frame, as the game's own script does it. The enemy first: refused, nothing has happened yet. Our half has no defender:
        // that move would leave its defender with 1 health.
        bool StartSave()
        {
            const StringId64 n = g_pulled.npc, him = LivePartnerCopy();
            const auto& s = *g_pulled.save;
            if (!him || !SaveAnchor(s, n)) return false;
            const uint64_t ap = MEMORY::ALLOC_BOUND_FRAME(Vector3(g_saveAp[0], g_saveAp[1], g_saveAp[2]), Quaternion(0.0f, std::sin(g_saveAp[3] * 0.5f), 0.0f, std::cos(g_saveAp[3] * 0.5f)));
            if (!ap || ap == ~0ull) return false;
            const bool foe = DC::Call<"start-melee-action">(him, n, s.foe, ap, 0ull, 0ull, 0ull, 0ull) == 1;
            const bool ours = foe && DC::Call<"start-melee-action">(SID("player"), 0ull, s.victim, ap, 0ull, 0ull, 0ull, 0ull) == 1;
            TO1_LOG("[pull] the game's own rescue: enemy and copy %s, our half %s, its health %.0f\n", foe ? "start" : "REFUSED", ours ? "starts" : "REFUSED", EnemyHealth(n));
            if (foe) { g_pulled.off = true; g_pulled.at = g_clock; g_pulled.him = him; }
            return foe;
        }
    }

    bool JustPulledOff() { return g_pulled.off && g_clock - g_pulled.at < downed::kPullHard; }

    StringId64 PullTarget()
    {
        if (!g_rvNpc || g_clock - g_rvLast > 0.25f || g_rvDeadAt.count(g_rvNpc) || !ENTITY::DOES_EXIST(g_rvNpc) || IsDead(g_rvNpc)) return 0;
        for (NetPlayer& p : NetPlayers::Remotes())
            if (p.spawned && p.State().inMelee == 3) return g_rvNpc;
        return 0;
    }

    void AskPull(StringId64 npc, uint32_t save, float left)
    {
        SendStatus(npc, static_cast<uint8_t>(coop::kCoopStatusRequest | coop::kCoopStatusPull), save ? save | g_rvSeq << 8 : 0u, left);
        TO1_LOG("[pull] we pull %016llX off the partner (rescue %u, %.2f s)\n", static_cast<unsigned long long>(npc), save, left);
    }

    uint32_t SaveOffer(float (&ap)[4], bool& runs)
    {
        if (!g_rvNpc || g_clock - g_rvLast > 0.25f) return 0;
        memcpy(ap, g_rvAp, sizeof ap);
        runs = (g_rvSave & downed::anim::kSaveRuns) != 0;
        return g_rvSave & 0xFF;
    }

    void OnEnemyStatus(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        (void)senderSlot;
        size_t sz = size;
        if (!EpochOk(data, sz, __func__) || sz < sizeof(CoopEnemyStatusEvent) - sizeof(uint32_t)) return;
        CoopEnemyStatusEvent e{};
        memcpy(reinterpret_cast<uint8_t*>(&e) + sizeof(uint32_t), data, sizeof(e) - sizeof(uint32_t));
        const StringId64 npc = e.npc;
        if (!npc || IsPuppet(npc)) return;
        const uintptr_t proc = ENTITY::DOES_EXIST(npc) ? static_cast<uintptr_t>(DcManager::LookupObject(npc)) : 0;
        if (proc ? IsDead(npc) || !IsOfClass(proc, kRvaCharacterClassId) : (e.bits & coop::kCoopStatusRequest) != 0) return;   // the burn call below trusts its argument
        if (e.bits & coop::kCoopStatusRequest) {                   // the partner's copy caught fire / was stunned by its throw: so is the real enemy
            if (e.bits & coop::kCoopStatusPull) { PulledOff(npc, e.stunFlags, e.stunLeft); return; }
            if (!OwnedHere(npc)) return;
            if ((e.bits & coop::kCoopStatusBurning) && !OnFireAt(proc) && StartBurnAt(proc))
                TO1_LOG("[status] partner's copy of %016llX caught fire: ignited here\n", static_cast<unsigned long long>(npc));
            if ((e.bits & coop::kCoopStatusStunned) && npc != g_rvNpc && !BossIgcHolds(npc) && DC::Call<"character-in-finisher?">(npc) != 1
                && DC::Call<"npc-is-stunned?">(npc) != 1 && DC::Call<"npc-in-melee-with-player?">(npc) != 1) {
                DC::Call<"npc-stun">(npc, coop::StunCopySecs(e.stunLeft), e.stunFlags);
                TO1_LOG("[status] partner's throw stunned its copy of %016llX -> %s\n", static_cast<unsigned long long>(npc),
                    DC::Call<"npc-is-stunned?">(npc) == 1 ? "stunned here" : "refused");
            }
            return;
        }
        if (OwnedHere(npc)) return;                                 // our AI runs it: only the owner's state is shown
        const auto it = g_statusRx.find(npc);
        if (it != g_statusRx.end() && it->second.received && !coop::StatusSeqNewer(e.seq, it->second.seq)) return;   // an older update arrived late
        if (it == g_statusRx.end() && g_statusRx.size() >= 512) return;                       // bound: a wave is far smaller
        const uint8_t was = it != g_statusRx.end() ? it->second.bits : 0;
        auto& rx = g_statusRx[npc];
        rx.seq = e.seq;
        rx.received = true;
        rx.bits = e.bits;
        if (!proc) { rx.bits &= coop::kCoopStatusFlashlight; return; }   // the host's enemy is born about 1 s before ours, and its light is said once: kept for our copy
        if (const auto f = g_followers.find(npc); net::session::IsHost() && f != g_followers.end()) f->second.hostArmed = (e.bits & coop::kCoopStatusArmed) != 0;
        if (!(e.bits & coop::kCoopStatusStunned) || e.stunLeft != 0.f) rx.mirrorEnd = 0;
        const bool burning = (e.bits & coop::kCoopStatusBurning) != 0;
        if (burning && !OnFireAt(proc)) {
            const bool ok = StartBurnAt(proc);
            TO1_LOG("[status] %016llX burns on its owner: copy ignited%s\n", static_cast<unsigned long long>(npc), ok ? "" : " (FAILED)");
        }
        else if (!burning && (was & coop::kCoopStatusBurning) && OnFireAt(proc)) {
            DC::Call<"npc-put-out-fire">(npc);
            TO1_LOG("[status] %016llX fire out on its owner: copy put out\n", static_cast<unsigned long long>(npc));
        }
        if ((e.bits & coop::kCoopStatusStunned) && !(was & coop::kCoopStatusStunned) && DC::Call<"npc-is-stunned?">(npc) != 1) {
            const float left = coop::StunCopySecs(e.stunLeft);     // a stun with no timer is not 10 s here
            DC::Call<"npc-stun">(npc, left, e.stunFlags);           // needs the copy's stun enabled (npc+0x2AF3 bit5), as on the owner
            TO1_LOG("[status] %016llX stunned on its owner: copy stunned %.1f s (flags %08X) -> %s\n", static_cast<unsigned long long>(npc),
                left, e.stunFlags, DC::Call<"npc-is-stunned?">(npc) == 1 ? "stunned" : "refused");
            if (e.stunLeft == 0.f && DC::Call<"npc-is-stunned?">(npc) == 1) {
                const auto ctrl = HitCtrlOf(proc);
                if (San(ctrl)) rx.mirrorEnd = Rd<int64_t>(ctrl + 0x738);
            }
        }
        else if (rx.mirrorEnd && (was & coop::kCoopStatusStunned) && DC::Call<"npc-is-stunned?">(npc) == 1) {
            const auto ctrl = HitCtrlOf(proc), clock = Rd<uintptr_t>(proc + 0xD0);
            int64_t now = 0, end = 0, until = 0;
            if (San(ctrl) && San(clock) && SafeRW(clock + 0x10, &now, sizeof now, false)
                && SafeRW(ctrl + 0x738, &end, sizeof end, false)
                && coop::RenewMirrorStun(rx.mirrorEnd, end, now, until)
                && Wr<int64_t>(ctrl + 0x738, until)) rx.mirrorEnd = until;
        }
        // the owner's stun is over: so is ours (it never ended here before; after an aggro swap the new owner's real AI kept it)
        else if (!(e.bits & coop::kCoopStatusStunned) && (was & coop::kCoopStatusStunned) && DC::Call<"npc-is-stunned?">(npc) == 1) {
            const bool ok = EndStunAt(proc);
            TO1_LOG("[status] %016llX stun over on its owner: copy's stun ended%s\n", static_cast<unsigned long long>(npc), ok ? "" : " (FAILED)");
        }
    }

    // the other PC's gore on our copy of an enemy (or on the real one: the partner's shot may have landed the gore)
    void OnEnemyGore(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        (void)senderSlot;
        size_t sz = size;
        if (!EpochOk(data, sz, __func__) || sz < offsetof(CoopGoreEvent, piece) - sizeof(uint32_t)) return;
        CoopGoreEvent e{};
        memcpy(reinterpret_cast<uint8_t*>(&e) + sizeof(uint32_t), data, (std::min)(sz, sizeof(e) - sizeof(uint32_t)));
        const int n = (std::min)(static_cast<int>(e.count), kCoopGoreMaxPieces);
        if (sz < CoopGoreWireSize(n) - sizeof(uint32_t)) return;
        StringId64 npc = e.npc;
        if (e.flags & kCoopGorePlayer)                          // the partner died gored: its copy here
            npc = senderSlot < kMaxNetPlayers && NetPlayers::BySlot(senderSlot).IsActiveRemote() ? NetPlayers::BySlot(senderSlot).npcSid : 0;
        else if (IsPuppet(npc)) return;
        if (!npc || !ENTITY::DOES_EXIST(npc)) return;
        const uintptr_t proc = static_cast<uintptr_t>(DcManager::LookupObject(npc));
        if (!proc || !IsOfClass(proc, kRvaCharacterClassId)) return;
        GoreSeen* s = GoreOf(npc);
        if (!s) return;
        uint64_t rx[kCoopGoreMaxPieces] = {};
        std::memcpy(rx, e.piece, sizeof(uint64_t) * static_cast<size_t>(n));
        uint64_t keys[2 * kCoopGoreMaxPieces];                  // the severed keys (GoreKeys)
        coop::GoreLearn(s->sid, s->n, keys, coop::GoreKeys(rx, n, e.severe, keys));   // known from now on: what this adds here is never sent back
        if (e.limb > s->limb) s->limb = e.limb;
        if (const uint8_t armor = e.flags >> kCoopGoreArmorShift) {
            ArmorOff(proc, armor);
            s->armor |= armor;
        }
        uint64_t have[kCoopGoreMaxPieces];
        uint8_t lv[14];
        uint16_t haveSev = 0;
        if (!ReadGore(proc, have, lv, &haveSev)) return;
        // a piece severed on the sender is spawned severed: Gore_SpawnPiece exe+3C1C90 passes severe 0 to Gore_BuildPieceState
        // exe+3BCA40 (level = severe + 2 for a piece def without area masks), the attack path exe+3BA6E0 passes the hit's byte; the
        // hook (TakeGoreForceSevere) makes this one call 1 = level 3, the engine's own severed apply (head stump, hidden joints, limb).
        const bool needSevere = coop::GoreSevereNeeded(e.level, lv);
        for (int i = 0; i < n; ++i) {
            const bool sev = ((e.severe >> i) & 1) != 0;
            bool here = false, hereSev = false;
            for (int k = 0; k < kCoopGoreMaxPieces; ++k) if (rx[i] && have[k] == rx[i]) { here = true; hereSev = ((haveSev >> k) & 1) != 0; }
            if (!rx[i] || (sev ? (hereSev || !needSevere) : here)) continue;
            if (sev) g_goreSevereTid.store(GetCurrentThreadId(), std::memory_order_relaxed);
            DC::Call<"spawn-gore-piece">(rx[i], npc, 0ull, 0ull, 1ull, 0ull);   // piece, character, no limb anim, -, look diff now, -
            g_goreSevereTid.store(0, std::memory_order_relaxed);   // also when the engine bailed before Gore_BuildPieceState
        }
        if (e.limb && IsOfClass(proc, kRvaInfectedClassId) && Rd<int32_t>(proc + 0x4B40) == 0 && !IsDead(npc))
            DC::Call<"infected-make-legless">(npc, 0ull, 0ull, 0ull, 0ull, 0ull, 0ull);
        if ((e.flags & kCoopGoreRest) && !OwnedHere(npc)) {
            float cur[3];
            if (IsDead(npc) && IsRagdolling(npc) && RagdollBody0(proc, cur)) {
                const float dx = e.rest[0] - cur[0], dz = e.rest[2] - cur[2];
                // the distance. Moves people only, as before: the native teleports the body in one frame (visible)
                if (coop::GoreRestMoveOk(dx * dx + dz * dz, e.rest[1] - cur[1]) && IsOfClass(proc, kRvaHumanClassId))
                    DC::Call<"move-ragdoll-to-position">(npc, MEMORY::ALLOC_VECTOR({ e.rest[0], e.rest[1], e.rest[2] }));
            }
        }
    }

    // called by the Gore_Apply exe+3BE960 hook after the engine applied a request whose state (req+0x20, 0xB8 bytes copied
    // before the call) severs an area: each severed piece the character now really has at level 3 (Gore_Apply refuses level 3 without
    // dismemberment, char+0x9FE bit0) goes to the ring for TickGore. Any thread: no allocation, no lock, no log.
    uint32_t GoreGeneration() { return g_goreGeneration.load(std::memory_order_acquire); }
    void NoteGoreApplied(uintptr_t ch, const uint8_t* reqState, uint32_t generation)
    {
        if (generation != GoreGeneration()) return;
        uint8_t cur[0x38], areas[0x38];
        if (!ch || !SafeRW(ch + 0x1A40, cur, sizeof cur, false)) return;
        std::memcpy(areas, reqState, sizeof areas);
        for (int a = 0; a < 14; ++a) if (cur[a * 4 + 2] != 3) areas[a * 4 + 2] = 0;   // not severed here after all
        const uint16_t slots = coop::GoreSevereSlots(areas);
        for (int k = 0; k < kCoopGoreMaxPieces; ++k) {
            uint64_t sid = 0;
            std::memcpy(&sid, reqState + 0x38 + 8 * k, sizeof sid);
            if (!((slots >> k) & 1) || !sid) continue;
            g_goreSev.Push({ { EnemyProcessId(ch), sid }, generation });
        }
    }

    // true once, on OnEnemyGore's thread, for the Gore_BuildPieceState call of the severed piece it is spawning
    bool TakeGoreForceSevere()
    {
        uint32_t tid = g_goreSevereTid.load(std::memory_order_relaxed);
        return tid && tid == GetCurrentThreadId() && g_goreSevereTid.compare_exchange_strong(tid, 0);
    }

    bool IsClientOwned(StringId64 npc)
    {
        return npc && (net::session::IsHost() ? g_clientOwnedHost.count(npc) != 0 : g_clientOwnedLocal.count(npc) != 0);
    }

    StringId64 EnemyByProcessId(uint32_t pid)
    {
        if (!pid) return 0;
        std::lock_guard<std::mutex> lk(g_enemyIdsLock);
        for (const auto& [eid, npc] : g_enemyIds) if (eid == pid) return npc;
        return 0;
    }

    void OnEnemyFire(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        (void)senderSlot;
        size_t sz = size;
        if (!EpochOk(data, sz, __func__) || sz < sizeof(NetSid64)) return;
        NetSid64 npc = 0;
        memcpy(&npc, data, sizeof(npc));
        if (npc == SID("pnr-partner-companion")) npc = g_remoteBuddyCopySid;   // its bullets do no damage here (IsFollowerPtr)
        else {
            if (net::session::IsHost() && g_clientOwnedHost.count(npc) == 0) return;   // host only replays client-owned gunfire
            if (!net::session::IsHost() && g_clientOwnedLocal.count(npc) != 0) return; // client already fired natively
            if (npc && IsPuppet(npc)) return;
        }
        if (!npc || !ENTITY::DOES_EXIST(npc)) return;
        if (IsDead(npc)) return;
        // an NPC holding a player-only fire weapon (flamethrower) must not fire it (exe+117EFA2)
        const auto rw = g_rxWeapon.find(npc);
        if ((rw != g_rxWeapon.end() && coop::IsPlayerOnlyNpcFireWeapon(rw->second))
            || coop::IsPlayerOnlyNpcFireWeapon(net::engine::GetCharacterWeaponIdGuarded(static_cast<uintptr_t>(DcManager::LookupObject(npc)))))
            return;
        const uintptr_t copy = static_cast<uintptr_t>(DcManager::LookupObject(npc)), bow = net::engine::GetCharacterWeaponGuarded(copy);
        if (const uint64_t ammo = bow ? Rd<uint64_t>(bow + kRvaWeaponAmmo) : 0; sz > sizeof(npc) && (ammo == kArrowExplosiveScar || ammo == kArrowScar)) {
            const uint64_t his = data[sizeof(npc)] ? kArrowExplosiveScar : kArrowScar;
            if (his != ammo) DC::Call<"weapon-process-switch-ammo">(DC::Call<"npc-get-weapon-process-id">(npc), his);
            if (his == kArrowExplosiveScar) RememberHarmlessCopy(copy, 5000);   // the partner's PC relays the real blast
        }
        DC::Call<"npc-fire-weapon">(npc, 0ull, 0ull);                  // visual: its bullets do no damage here
        if (npc == g_remoteBuddyCopySid && g_remoteBuddyWeapon == SID("bow-lev")) g_remoteBuddyNockAt = g_clock + 1.0f;
    }

    void OnEnemyWeapon(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        size_t sz = size;
        const bool fromClient = net::session::IsHost();   // the host takes a client-owned enemy's weapon from the client
        if ((fromClient ? senderSlot == 0 : senderSlot != 0) || !g_encEpoch || !EpochOk(data, sz, __func__) || sz < 2 * sizeof(NetSid64)) return;
        NetSid64 npc = 0, weapon = 0;
        memcpy(&npc, data, sizeof(npc));
        memcpy(&weapon, data + sizeof(NetSid64), sizeof(weapon));
        if (!npc || !weapon) return;
        if (fromClient && g_clientOwnedHost.count(npc) == 0) return;   // only while its AI runs there
        if (g_rxWeapon.size() >= 512 && !g_rxWeapon.count(npc)) return;   // bound: a wave is far smaller
        g_rxWeapon[npc] = weapon;                          // applied by TickFollowers, once per weapon id
    }

    void OnHoldout(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        size_t sz = size;
        if (senderSlot != 0 || net::session::IsHost() || !g_encEpoch || size < sizeof(CoopHoldoutEvent) || !EpochOk(data, sz, __func__)) return;
        RefreshClockRoute();
        CoopHoldoutEvent e{};
        std::memcpy(reinterpret_cast<uint8_t*>(&e) + sizeof(uint32_t), data, sizeof(e) - sizeof(uint32_t));
        const bool won = coop::wavecopy::HoldoutWon(e.flags, e.total, e.kills, e.alive);
        if ((e.flags & 1) && !won) return;
        if (g_hoRx.encEpoch == g_encEpoch) {
            if (coop::wavecopy::HoldoutWon(g_hoRx.flags, g_hoRx.total, g_hoRx.kills, g_hoRx.alive)) return;
            // A reliable final result can arrive behind a later inactive snapshot.
            if (!won && !coop::wavecopy::HoldoutNewer(e.revision, g_hoRx.revision)) return;
        }
        e.encEpoch = g_encEpoch;
        g_hoRx = e;
        g_hoRxAt = g_clock;                                // applied by TickHoldoutClient on the main tick
    }

    void OnHoldoutDmg(uint8_t senderSlot, const uint8_t* data, uint8_t size)   // host, the client's running total
    {
        size_t sz = size;
        if (senderSlot == 0 || !net::session::IsHost() || !g_encEpoch || size < sizeof(CoopHoldoutDmgEvent) || !EpochOk(data, sz, __func__)) return;
        RefreshClockRoute();
        uint16_t total = 0;
        std::memcpy(&total, data, sizeof(total));
        const int d = coop::wavecopy::HoldoutPeerNew(total, g_hoPeerDmg);
        if (d <= 0) return;                                // late / repeated
        g_hoPeerDmg = total;
        g_hoPeerPending += d;                              // taken off the pool by TickHoldoutHost on the main tick
    }

    // the partner's copy of OUR companion was hit by an enemy whose AI runs there. Land it on the real companion
    // through the engine attack path (exe+395360 -> the NPC attack handler exe+497AB0: health, hit reaction, 'npc-attacked
    // broadcast), credited to our copy of that enemy. Hit reactions at most every 0.6 s; a hit inside that only lowers health
    // (never below 1: the engine keeps buddies alive the same way). In HOLDOUT the shared pool counts it (HoNoteRelayHit).
    void OnBuddyHurt(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        (void)senderSlot;
        size_t sz = size;
        if (!g_encEpoch || size < sizeof(CoopBuddyHurtEvent) || !EpochOk(data, sz, __func__)) return;
        CoopBuddyHurtEvent e{};
        std::memcpy(reinterpret_cast<uint8_t*>(&e) + sizeof(uint32_t), data, sizeof(CoopBuddyHurtEvent) - sizeof(uint32_t));
        const StringId64 buddy = g_localBuddySid, atk = e.attacker;
        static int s_logs = 0;
        if (!buddy || !ENTITY::DOES_EXIST(buddy) || IsDead(buddy) || !(e.damage >= 1.0f && e.damage < 500.0f)) return;
        if (!atk || !ENTITY::DOES_EXIST(atk) || IsDeadOrZeroHp(atk)) {
            if (s_logs++ < 40) TO1_LOG("[companion] partner says %016llX hit its copy of our companion for %.1f -> ignored: attacker missing / dead here\n",
                static_cast<unsigned long long>(atk), e.damage);
            return;
        }
        const uintptr_t b = static_cast<uintptr_t>(DcManager::LookupObject(buddy));
        const uintptr_t a = static_cast<uintptr_t>(DcManager::LookupObject(atk));
        if (!b || !a) return;
        if (HoldoutHere() && HoActive() && DC::Call<"get-symbol">(kHoBuddyVar, kHoMgr) == buddy) HoNoteRelayHit();
        static float s_react = -100.0f;
        const float h0 = ENTITY::GET_HEALTH(buddy);
        bool landed = false;
        if (g_clock - s_react >= 0.6f) {
            s_react = g_clock;
            net::hooks::AllowReplayDamage(true);
            landed = net::engine::FireAttackEx(b, a, a, e.weapon ? e.weapon : SID("pistol-beretta"), e.damage, e.attackKind == 1 ? 1 : 0)
                || ENTITY::GET_HEALTH(buddy) < h0;
            net::hooks::AllowReplayDamage(false);
        }
        else if (h0 > 1.0f) ENTITY::SET_HEALTH(buddy, (std::max)(1.0f, h0 - e.damage));
        if (s_logs++ < 40)
            TO1_LOG("[companion] partner's copy of our companion hit by %016llX for %.1f (kind=%u) -> %s, hp %.0f -> %.0f\n",
                static_cast<unsigned long long>(atk), e.damage, static_cast<unsigned>(e.attackKind),
                landed ? "attack landed on the real companion" : "health only (reaction cooldown / not landed)", h0, ENTITY::GET_HEALTH(buddy));
    }

    // the partner's boss cinematic reached its animation -> ours is forced from its wait state (TickBossIgc).
    void OnBossIgc(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        (void)senderSlot;
        size_t sz = size;
        if (!g_encEpoch || size < sizeof(CoopBossIgcEvent) || !EpochOk(data, sz, __func__)) return;
        CoopBossIgcEvent e{};
        std::memcpy(reinterpret_cast<uint8_t*>(&e) + sizeof(uint32_t), data, sizeof(CoopBossIgcEvent) - sizeof(uint32_t));
        for (int i = 0; i < kBossIgcN; ++i)
            if (kBossIgc[i].proc == e.proc && kBossIgc[i].start == e.state) ForceBossIgc(i, "the partner's cinematic plays");
    }

    bool RatKingReplayNow() { return g_rkReplayTid.load(std::memory_order_relaxed) == GetCurrentThreadId(); }

    void OnCapture(uint8_t senderSlot, const uint8_t* data, uint8_t size)   // either role
    {
        (void)senderSlot;
        size_t sz = size;
        if (!g_encEpoch || size < sizeof(CoopCaptureEvent) || !EpochOk(data, sz, __func__)) return;
        if (data[0] & 1) g_sg.rx = true;                   // applied by TickCapture on the main tick
        if (const uint8_t s = (data[0] >> 1) & 7; !net::session::IsHost() && s >= 1 && s <= 4) g_sg.hostSafe = s;
    }

    void OnEncEnd(uint8_t senderSlot, const uint8_t* data, uint8_t size)    // either role, acted on in TickEncEnd
    {
        (void)senderSlot;
        size_t sz = size;
        if (!g_encEpoch || size < sizeof(CoopEncEndEvent) || !EpochOk(data, sz, __func__)) return;
        if ((data[0] & 2) && g_eeWonAt < 0.0f) {
            g_eeWonAt = g_clock;
            g_eeDecided = true;
            TO1_LOG("[enc-end] the partner's fight is won: nothing can hurt us any more (encounter %u)\n", g_encEpoch);
        }
        if (!(data[0] & 1) || g_eeRx) return;
        g_eeRx = true;
        g_eeRxAt = g_clock;
        g_eeDecided = true;
    }

    bool IsCaptureSafe(StringId64 obj) { return SgSiteOf(obj) >= 0; }
    bool EncounterDecided() { return g_eeDecided.load(std::memory_order_relaxed); }

    bool HoldoutBuddyDead()                                // for the mutual wipe (coop.cpp TickNoReturnDeath)
    {
        if (!HoldoutHere()) return false;
        const uint64_t r = DC::Call<"get-boolean">(kHoBuddyDead, kHoMgr);
        return r != ~0ull && (r & 1) != 0;
    }

    bool IsFollowerPtr(uintptr_t npc)
    {
        if (!npc) return false;
        for (int i = 0; i < kMaxFollowerPtrs; ++i)
            if (g_followerPtrs[i].load(std::memory_order_relaxed) == npc) return true;
        // the object may have moved since the last publish (heap compaction): its ProcessId still matches
        const uint32_t pid = EnemyProcessId(npc);
        if (pid)
            for (int i = 0; i < kMaxFollowerPtrs; ++i)
                if (g_followerPids[i].load(std::memory_order_relaxed) == pid) return true;
        return false;
    }

    bool IsGuardedEnemyPtr(uintptr_t npc)
    {
        if (!npc || g_guardedEnemyCount.load(std::memory_order_acquire) <= 0) return false;
        for (int i = 0; i < kMaxGuardedEnemies; ++i)
            if (g_guardedEnemyPtrs[i].load(std::memory_order_relaxed) == npc) return true;
        // the object may have moved since the last publish (heap compaction): its ProcessId still matches
        const uint32_t pid = EnemyProcessId(npc);
        if (pid)
            for (int i = 0; i < kMaxGuardedEnemies; ++i)
                if (g_guardedEnemyPids[i].load(std::memory_order_relaxed) == pid) return true;
        return false;
    }

    void ClearGuardedEnemy(uintptr_t ptr, uint32_t pid)
    {
        for (int i = 0; i < kMaxGuardedEnemies; ++i) {
            const bool hit = (ptr && g_guardedEnemyPtrs[i].load(std::memory_order_relaxed) == ptr)
                || (pid && g_guardedEnemyPids[i].load(std::memory_order_relaxed) == pid);
            if (!hit) continue;
            g_guardedEnemyPids[i].store(0, std::memory_order_relaxed);
            g_guardedEnemyPtrs[i].store(0, std::memory_order_relaxed);
        }
    }

    void ClearGuardedEnemyByHealth(uintptr_t healthComp)
    {
        if (!healthComp || g_guardedEnemyCount.load(std::memory_order_acquire) <= 0) return;
        for (int i = 0; i < kMaxGuardedEnemies; ++i) {
            const uintptr_t p = g_guardedEnemyPtrs[i].load(std::memory_order_relaxed);
            if (p < 0x10000) continue;
            uintptr_t hc = 0;
            if (SafeRW(p + 0x610, &hc, sizeof hc, false) && hc == healthComp) {
                g_guardedEnemyPids[i].store(0, std::memory_order_relaxed);
                g_guardedEnemyPtrs[i].store(0, std::memory_order_relaxed);
            }
        }
    }

    void ClearAllGuardedEnemies()
    {
        g_guardedEnemyCount.store(0, std::memory_order_release);
        for (int i = 0; i < kMaxGuardedEnemies; ++i) {
            g_guardedEnemyPtrs[i].store(0, std::memory_order_relaxed);
            g_guardedEnemyPids[i].store(0, std::memory_order_relaxed);
        }
    }

    namespace {
        void SendKillNow(StringId64 npc, const char* why)
        {
            Known& k = g_known[npc];
            if (k.dead) return;
            coop::loot::OnLocalEnemyDied(npc);             // executions / grab kills roll the shared drop too (repeat after a death stream is harmless)
            std::vector<CoopEnemyEntry> kill{ { npc, 0.0f, 1 } };
            FlushDamage(kill);
            k.dead = true;
            k.health = 0.0f;
            TO1_LOG("[enemies] we killed %016llX (%s)\n", static_cast<unsigned long long>(npc), why);
        }

        // Yield ordinary pose channels to the paired melee/grab stream on either PC.
        void TickLocalGrab()
        {
            // Both roles use the victim stream. A host pairing with a delegated enemy
            // waits for TickAggroSplit to reclaim it before taking the capture channel.
            const auto eligible = [](StringId64 npc) {
                return npc != g_rvNpc && !BossIgcHolds(npc) && !g_clientOwnedHost.count(npc);
            };
            const uint64_t move = MELEE::GET_CURRENT_MELEE_ACTION(SID("player"));
            const bool playerInMelee = coop::LocalMeleeActive(DC::Call<"character-in-melee-attack?">(SID("player")), move);
            auto npcEngaged = [](StringId64 npc) {
                // An unrelated melee with a companion is not a pair with this player.
                return coop::PairedWithPlayer(DC::Call<"npc-in-melee-with-player?">(npc),
                    DC::Call<"characters-in-melee?">(npc, SID("player"), 0ull));
            };
            g_meleeOnTheirs = false;
            if (playerInMelee) for (StringId64 npc : g_clientOwnedHost)
                if (npc != g_rvNpc && !BossIgcHolds(npc) && ENTITY::DOES_EXIST(npc) && !IsDeadOrZeroHp(npc) && npcEngaged(npc)) { g_meleeOnTheirs = true; break; }
            StringId64 active = 0;
            if (playerInMelee) {
                if (g_localGrabNpc && eligible(g_localGrabNpc) && ENTITY::DOES_EXIST(g_localGrabNpc)
                    && coop::ShouldStreamLocalGrab(true, npcEngaged(g_localGrabNpc), IsDeadOrZeroHp(g_localGrabNpc))) {
                    active = g_localGrabNpc;
                }
                if (!active) {
                    for (const auto& [npc, f] : g_followers) {
                        (void)f;
                        if (!npc || !eligible(npc) || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc)) continue;
                        if (coop::ShouldStreamLocalGrab(true, npcEngaged(npc), IsDeadOrZeroHp(npc))) {
                            active = npc;
                            break;
                        }
                    }
                }
                if (!active) {
                    for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                        if (!npc || !eligible(npc) || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc)) continue;
                        if (coop::ShouldStreamLocalGrab(true, npcEngaged(npc), IsDeadOrZeroHp(npc))) {
                            active = npc;
                            break;
                        }
                    }
                }
            }

            if (move != g_ourMove) {
                g_ourMove = move;
                g_ourMoveAt = g_clock;
                g_saveRow = SaveFor(move, active);
            }
            // in the game's own rescue it is in a move with the partner's copy: he must go on seeing it as ours
            if (g_pulled.him && eligible(g_pulled.npc) && ENTITY::DOES_EXIST(g_pulled.npc) && !IsDeadOrZeroHp(g_pulled.npc)) active = g_pulled.npc;
            if (active != g_localGrabNpc) {
                const StringId64 prev = g_localGrabNpc;
                g_localGrabNpc = active;
                if (prev && g_vpNpc == prev && g_vpIsGrab) {
                    if (ENTITY::DOES_EXIST(prev) && IsDeadOrZeroHp(prev) && net::session::IsRunning()) {
                        // Died during grab (chokehold / shiv): hand off seamlessly to execution stream -> SendKillNow
                        g_vpIsGrab = false;
                        ResetVictimTiming();
                        TO1_LOG("[grab] we killed %016llX in a grab\n", static_cast<unsigned long long>(prev));
                    } else {
                        // Released / broke free alive: stop pose stream cleanly without killing host copy
                        NetSetVictimCaptureObj(0);
                        g_vpNpc = 0;
                        g_vpIsGrab = false;
                        TO1_LOG("[grab] we let go of %016llX\n", static_cast<unsigned long long>(prev));
                    }
                }
                if (active) {
                    const uintptr_t obj = static_cast<uintptr_t>(DcManager::LookupObject(active));
                    if (obj) ClearGuardedEnemy(obj, EnemyProcessId(obj));
                    DropCombatPoseCaches(active);
                    if (g_vpNpc && !g_vpIsGrab && obj && net::session::IsRunning()) {   // a grab outranks a death stream
                        const StringId64 dying = g_vpNpc;
                        NetSetVictimCaptureObj(0);
                        g_vpNpc = 0;
                        SendKillNow(dying, "a grab followed at once");
                    }
                    if (!g_vpNpc && obj && net::session::IsRunning()) {
                        g_vpNpc = active;
                        g_vpIsGrab = true;
                        ResetVictimTiming();
                        NetSetVictimCaptureObj(obj, EnemyProcessId(obj));
                        TO1_LOG("[grab] we grabbed %016llX\n", static_cast<unsigned long long>(active));
                    }
                }
            }
        }

        // after PulledOff, every frame, right after TickLocalGrab: our player must come out of the move, then the enemy reels
        void TickPulled()
        {
            const StringId64 n = g_pulled.npc;
            if (!n) return;
            const float t = g_clock - g_pulled.at;
            if (!g_pulled.off) {                              // the partner is still stepping in
                if (!HeldBy(n)) {
                    TO1_LOG("[pull] the struggle was over before the game's own rescue began\n");
                    if (n == g_localGrabNpc && downed::SelfState() == downed::State::Down) LetGo(n);     // another hit downed us in its grip: it lets go all the same
                    else g_pulled = {};
                } else if (g_ourMove != g_pulled.save->loop || (t >= 0.0f && !StartSave())) LetGo(n);
                return;
            }
            if (!g_pulled.him && t >= downed::kPullBlock) { EndPulled(); return; }
            const bool gone = !ENTITY::DOES_EXIST(n) || IsDeadOrZeroHp(n);      // our player can still be in the move
            if (!g_pulled.seen && t >= 0.15f) {               // the engine starts his recovery when it next runs the move, not in the frame of the pull
                g_pulled.seen = true;
                TO1_LOG("[pull] our next move %016llX, the enemy's %016llX, its health %.0f\n", static_cast<unsigned long long>(MELEE::GET_CURRENT_MELEE_ACTION(SID("player"))),
                    gone ? 0ull : static_cast<unsigned long long>(MELEE::GET_CURRENT_MELEE_ACTION(n)), gone ? 0.0f : EnemyHealth(n));
            }
            // still the victim, and nobody else has us: the loop he was left in ends with the losing finisher. Our own strike on it is never cut
            if (!g_pulled.hard && t >= downed::kPullHard && downed::KillMove(downed::EnemyMoveFlags())
                && (!g_localGrabNpc || g_localGrabNpc == n) && !g_meleeOnTheirs && !BossIgcActive()
                && (!g_pulled.him || g_ourMoveAt < g_pulled.at)) {           // in the rescue only the old move: a new one is another enemy's grab
                g_pulled.hard = true;
                net::engine::StopMeleeAction(SID("player"));
                if (!gone && !g_pulled.him) DC::Call<"npc-abort-melee-action">(n);      // in the rescue it is in another one by now
                TO1_LOG("[pull] still in the move after %.2f s: cut hard (normal for a dog)\n", t);
            }
            if (g_pulled.him) {
                if (!gone && t < g_pulled.save->foeS && (t < 0.1f || DC::Call<"characters-in-melee?">(n, g_pulled.him, 0ull) == 1)) return;   // its half plays: no stun into that
                TO1_LOG("[pull] the game's own rescue ended after %.2f s%s\n", t, gone ? ": it is dead" : "");
                if (!gone && DC::Call<"npc-in-melee-with-player?">(n) == 1 && !downed::EnemyMoveFlags()) EndPulled();     // our own strike has it already
                else LetGo(n);                                // dead too: our player can still be in the old move
                return;
            }
            if (gone || g_pulled.stunned || DC::Call<"npc-in-melee-with-player?">(n) == 1) return;
            if (t < downed::kPullStunTry) {
                DC::Call<"npc-stun">(n, downed::kPullStun, 0x200u);
                g_pulled.stunned = DC::Call<"npc-is-stunned?">(n) == 1;
                if (g_pulled.stunned) TO1_LOG("[pull] stunned after %.2f s\n", t);
            } else if (!g_pulled.told) {
                g_pulled.told = true;
                TO1_LOG("[pull] it refuses the stun\n");
            }
        }

        // the enemy with this ProcessId: our followers first, then every enemy alive here (0 = not known)
        StringId64 NpcByProcessId(uint32_t pid)
        {
            if (!pid) return 0;
            for (const auto& [sid, f] : g_followers)
                if (f.pid == pid) return sid;
            for (StringId64 cand : FEDRA::GET_ALL_ENEMIES()) {
                if (!cand || IsPuppet(cand)) continue;
                const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(cand));
                if (o && EnemyProcessId(o) == pid) return cand;
            }
            return 0;
        }

        // drain hk_CoopBulletHit captures on the game thread and send NEVT_COOP_ENEMY_HIT
        // to whichever peer owns this enemy's AI (host-owned from client, or client-owned from host).
        void TickLocalBulletHits()
        {
            std::vector<LocalBulletHitCapture> batch;
            {
                std::lock_guard<std::mutex> lk(g_localHitsLock);
                if (g_localHits.empty()) return;
                batch.swap(g_localHits);
            }
            if (!net::session::IsRunning() || !net::session::IsConnected()) return;
            const bool isHost = net::session::IsHost();
            for (const auto& h : batch) {
                const StringId64 npc = NpcByProcessId(h.victimPid);   // shared with TickEnemyThrows
                if (!npc || IsPuppet(npc)) continue;
                // Only forward hits for enemies whose AI runs on the OTHER machine
                if (isHost && g_clientOwnedHost.count(npc) == 0) continue;
                if (!isHost && g_clientOwnedLocal.count(npc) != 0) continue;
                CoopEnemyHitEvent evt{};
                evt.npc = npc;
                evt.weapon = h.weapon;
                evt.damage = h.damage;
                memcpy(evt.relPos, h.relPos, sizeof(evt.relPos));
                memcpy(evt.hitDir, h.hitDir, sizeof(evt.hitDir));
                evt.hitPart = h.hitPart;
                evt.entry40 = h.entry40;
                evt.hitJointIdx = h.hitJointIdx;
                evt.hasHitJoint = h.hasHitJoint;
                evt.hitFlags9B4 = h.hitFlags9B4;
                evt.hitFlags9B5 = h.hitFlags9B5;
                evt.hitFlags = h.hitFlags;
                net::session::SendEvent(NEVT_COOP_ENEMY_HIT, evt);
            }
        }

        // send the throws of enemies whose AI runs HERE (host: not delegated; client: delegated to us).
        // A copy never throws on its own (AI off), and our replays are filtered by g_inThrowReplay + this owner rule.
        void TickEnemyThrows()
        {
            EnemyThrowCapture batch[kThrowQueue];
            int n = 0;
            {
                std::lock_guard<std::mutex> lk(g_throwLock);
                n = g_throwQueueN;
                for (int i = 0; i < n; ++i) batch[i] = g_throwQueue[i];
                g_throwQueueN = 0;
            }
            const uint32_t muted = g_mutedGrenades.load(std::memory_order_relaxed);
            if (muted != g_mutedGrenadesLogged) {
                g_mutedGrenadesLogged = muted;
                if (muted <= 30) TO1_LOG("[enemy-throw] copy grenade muted (#%u): that enemy's AI runs on the other PC, whose throw is replayed here\n", muted);
            }
            if (!n || !g_encEpoch || !net::session::IsRunning() || !net::session::IsConnected()) return;
            const bool isHost = net::session::IsHost();
            for (int i = 0; i < n; ++i) {
                const EnemyThrowCapture& c = batch[i];
                StringId64 npc = NpcByProcessId(c.pid);
                if (!npc)                                  // killed by the hit that made it drop its grenade
                    for (const auto& [sid, k] : g_known)
                        if (EnemyProcessId(static_cast<uintptr_t>(DcManager::LookupObject(sid))) == c.pid) { npc = sid; break; }
                if (!npc || IsPuppet(npc)) continue;
                // a client-owned enemy's death bomb is thrown after TickFollowers dropped it from g_clientOwnedLocal
                if (isHost ? g_clientOwnedHost.count(npc) != 0 : (g_clientOwnedLocal.count(npc) == 0 && g_ownedDeadLocal.count(npc) == 0)) continue;
                CoopEnemyThrowEvent e{};
                e.encEpoch = g_encEpoch;
                e.npc = npc;
                e.item = c.item;
                e.kind = c.kind;
                memcpy(e.from, c.from, sizeof(e.from));
                memcpy(e.to, c.to, sizeof(e.to));
                memcpy(e.vel, c.vel, sizeof(e.vel));
                if ((e.kind != kInfBurstAttack && !coop::EnemyThrowMoving(e.item, e.vel)) || !CoopEnemyThrowSanitize(e)) continue;
                net::session::SendEvent(NEVT_COOP_ENEMY_THROW, e);
            }
        }

        // ATTACKER side
        void TickVictimPose()
        {
            if (!g_vpNpc) return;
            const StringId64 npc = g_vpNpc;
            const float age = g_clock - g_vpStart;
            const bool gone = !ENTITY::DOES_EXIST(npc);
            // IsRagdolling (the dead-ragdoll flag) is set at about the moment of death: 8 of the 12 streams in the
            // run ended at exactly this 0.6 s gate with the death motion still playing. Now: until the captured
            // pose has held still for 8 packets (~0.27 s).
            // or once the capture stopped (live: 29 of 33 such streams ran to the 4 s cap, many with packets ending
            // 1-2 s early; the partner let the copy go 0.5 s after the last one and it stood up until the late kill landed)
            const bool limp = !gone && coop::VictimStreamSettled(g_vpIsGrab, age, g_vpStill, g_vpPackets, g_vpMiss);
            // the game rolls the drop a few frames after the death, and 1-3 s later the name leads to the ragdoll object, so asking
            // only at both ends of the stream lost it (host: 2 of 16 "capture stopped" streams sent one, "time" 11 of 11)
            if (!g_vpIsGrab && !g_vpRollSent && coop::loot::DropRolled(npc)) { g_vpRollSent = true; coop::loot::OnLocalEnemyDied(npc); }
            // death / execution 6 -> 4 s: the kill reaches the partner sooner. A hostage stays as long as TickLocalGrab still sees the pair
            const float maxAge = !g_vpIsGrab ? 4.0f : g_localGrabNpc == npc ? 1e9f : 20.0f;
            if (gone || limp || age > maxAge || !net::session::IsRunning()) {
                const bool wasGrab = g_vpIsGrab;
                NetSetVictimCaptureObj(0);
                g_vpNpc = 0;
                g_vpIsGrab = false;
                if (wasGrab) TO1_LOG("[grab] %016llX: our grab is no longer shown to the partner (%s after %.1f s)\n", static_cast<unsigned long long>(npc), gone ? "gone" : "too long", age);
                // a victim despawned mid-stream is still a kill (its copy would stand up alive otherwise)
                if (!wasGrab) SendKillNow(npc, gone ? "it is gone here" : "by hand");
                return;
            }
            if (g_clock < g_vpNext) return;
            g_vpNext = g_clock + 1.0f / 30.0f;
            static float q[kCoopPoseJoints][4];
            float t0[3];
            int n = 0;
            if (!NetGetVictimPose(&n, t0, q)) { ++g_vpMiss; return; }
            g_vpMiss = 0;
            const Transform t = LOCATOR::GET_TRANSFORM(npc);
            {   // stillness against the previous packet
                static float s_q[kCoopPoseJoints][4], s_t0[3], s_pos[3];
                static int s_n = 0;
                const float pos[3] = { t.Position.x, t.Position.y, t.Position.z };
                g_vpStill = (g_vpPackets > 0 && s_n == n && coop::PoseHeldStill(q, s_q, n, t0, s_t0, pos, s_pos)) ? g_vpStill + 1 : 0;
                memcpy(s_q, q, sizeof(float) * 4 * n);
                memcpy(s_t0, t0, sizeof s_t0);
                memcpy(s_pos, pos, sizeof s_pos);
                s_n = n;
            }
            static CoopVictimPosePayload pkt;
            pkt.npc = npc;
            pkt.seq = ++g_vpSeq;
            pkt.encEpoch = g_encEpoch;
            pkt.pos[0] = t.Position.x; pkt.pos[1] = t.Position.y; pkt.pos[2] = t.Position.z;
            pkt.rot[0] = t.Rotation.x; pkt.rot[1] = t.Rotation.y; pkt.rot[2] = t.Rotation.z; pkt.rot[3] = t.Rotation.w;
            pkt.count = static_cast<uint16_t>(n);
            pkt.pad = g_vpIsGrab ? 0 : 1;              // 1 = a death / execution: the partner may not melee / grab it any more
            memcpy(pkt.t0, t0, sizeof t0);
            for (int j = 0; j < n; ++j) pkt.q[j] = PackPoseQuat(q[j]);
            const int more = g_vpIsGrab ? AddSaveOffer(pkt, npc) : 0;
            net::session::SendCoopVictimPose(&pkt, offsetof(CoopVictimPosePayload, q) + sizeof(uint32_t) * (n + more));
            ++g_vpPackets;
        }

        // the held copy (g_rvNpc) takes this pose and place
        void PoseHeldEnemy(const CoopVictimPosePayload& pkt)
        {
            const int n = pkt.count;
            const uintptr_t obj = static_cast<uintptr_t>(DcManager::LookupObject(pkt.npc));
            const uintptr_t ac = obj ? Rd<uintptr_t>(obj + 0x1B8) : 0;
            if (!ac) return;
            if (NetLearnEnemyRig(obj)) { g_crRigMismatch.clear(); ++g_rigLearnGen; }   // gen
            static float q[kCoopPoseJoints][4];
            for (int j = 0; j < n; ++j) UnpackPoseQuat(pkt.q[j], q[j]);
            NetSetRemoteVictimPose(ac, EnemyProcessId(obj), obj, n, pkt.t0, q);
            memcpy(g_rvQ, q, sizeof(float) * 4 * n);
            memcpy(g_rvT0, pkt.t0, sizeof g_rvT0);
            g_rvN = n;
            memcpy(g_rvPos, pkt.pos, sizeof g_rvPos);
            memcpy(g_rvRot, pkt.rot, sizeof g_rvRot);
            // the combat stream goes on from here, not from where the punch / grab began
            if (const auto f = g_followers.find(pkt.npc); f != g_followers.end()) SetFollowTarget(f->second, pkt.pos, true);
        }

        // PARTNER side: keep the posed copy where the attacker's game has it; let go when the
        // stream stops (the kill follows from the attacker).
        void TickRxVictimPose(float dt)
        {
            // player-disable-melee takes the dodge away too: not while somebody else can hit us
            const auto otherFoe = [](const Vector3& pp) {
                for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                    if (!npc || npc == g_rvNpc || g_rvDeadAt.count(npc) || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDeadOrZeroHp(npc)) continue;
                    const Vector3 ep = LOCATOR::GET_TRANSFORM(npc).Position;
                    const float dx = pp.x - ep.x, dy = pp.y - ep.y, dz = pp.z - ep.z;
                    if (dx * dx + dy * dy + dz * dz < 16.0f) return true;
                }
                return false;
            };
            // an enemy the partner executes / killed (kill held until its body settles): our player may not melee, grab or execute it
            // (run: the host executed 74D7B067.. 1.6 s and F752B794.. 3.4 s after the client's death-pose stream for it had arrived)
            for (auto it = g_rvDeadAt.begin(); it != g_rvDeadAt.end();) {
                const StringId64 npc = it->first;
                if (g_clock - it->second > 3.0f || g_clock < it->second || !ENTITY::DOES_EXIST(npc) || IsDead(npc)) { it = g_rvDeadAt.erase(it); continue; }
                ++it;
                const Vector3 pp = LOCATOR::GET_TRANSFORM(SID("player")).Position, ep = LOCATOR::GET_TRANSFORM(npc).Position;
                const float dx = pp.x - ep.x, dy = pp.y - ep.y, dz = pp.z - ep.z;
                if (!(dx * dx + dy * dy + dz * dz < 9.0f)) continue;   // 3 m (NaN fails too)
                if (DC::Call<"npc-in-melee-with-player?">(npc) == 1) {
                    net::engine::StopMeleeAction(SID("player"));
                    TO1_LOG("[grab] our melee on %016llX was stopped: the partner already killed it\n", static_cast<unsigned long long>(npc));
                }
                if (!otherFoe(pp)) DC::Call<"player-disable-melee">();                  // per-frame settings (exe+C990E0 / E775E0, priority 100)
                DC::Call<"player-disable-grab-melee-moves">();
                DC::Call<"player-set-stealth-attack-cooldown">(SID("player"), 0.25f);   // the stealth grab too (as TickGrabBlock)
            }
            // the killed copy's last pose is let go 0.3 s after its ragdoll started (at once if a new stream owns it)
            if (g_rvDying && (g_rvNpc || GetTickCount64() - g_rvDyingMs > 300)) {
                if (!g_rvNpc) NetClearRemoteVictimPose();
                g_rvDying = 0;
            }
            if (!g_rvNpc) return;
            RefreshVictimLease(g_rvNpc); // through the release frame, even after the final packet
            if (ENTITY::DOES_EXIST(g_rvNpc) && IsDead(g_rvNpc)) {
                // our own hit killed the enemy the partner's stream poses (OnVictimPose drops packets for a dead one). It was
                // held 0.5 s, guarded and locator-pinned at the last streamed spot, until the stream timed out (host 18:17:06.269 /
                // 18:28:33.827, client 18:12:07.077, host 15:08:15.638): let it go now, as ApplyDeath does for the partner's kill.
                TO1_LOG("[grab] we killed %016llX while the partner held it\n", static_cast<unsigned long long>(g_rvNpc));
                if (NetTakeVictimPoseApplied() > 0) { g_rvDying = g_rvNpc; g_rvDyingMs = GetTickCount64(); }
                else NetClearRemoteVictimPose();
                net::hooks::SetGuardedReplayEnemy(0);
                SetEnemyMeleeBlocked(g_rvNpc, false);
                g_rvNpc = 0;
                return;
            }
            // a death / execution stream (pad 1) that went quiet keeps its last pose until the kill lands (ApplyDeath
            // ragdolls from it) instead of standing up first (host 23:51:36.969: let go 1.1 s before the kill, then npc-die)
            const bool deathStream = g_rvDeadAt.count(g_rvNpc) != 0;
            if (!ENTITY::DOES_EXIST(g_rvNpc) || !coop::HoldVictimPose(deathStream, g_clock - g_rvLast)) {
                TO1_LOG("[grab] the partner let go of %016llX\n", static_cast<unsigned long long>(g_rvNpc));
                NetClearRemoteVictimPose();
                net::hooks::SetGuardedReplayEnemy(0);
                SetEnemyMeleeBlocked(g_rvNpc, false);      // restore melee when partner releases grab
                g_rvNpc = 0;
                return;
            }
            {   // a live partner grab / melee stream (pad 0) holds this enemy: our player may not melee, grab or execute it either
                // (the dead-guard above covers death / execution streams only). host 18:12:05: [melee-guard] aborted our melee on
                // 83C430D1.. at the friend's first grab packet, then the host punched it again (20 -> 5) and executed it at 06.548 while
                // the friend's grab went on -> both PCs killed it, each with its own animation.
                const Vector3 pp = LOCATOR::GET_TRANSFORM(SID("player")).Position, ep = LOCATOR::GET_TRANSFORM(g_rvNpc).Position;
                const float dx = pp.x - ep.x, dy = pp.y - ep.y, dz = pp.z - ep.z;
                if (dx * dx + dy * dy + dz * dz < 9.0f) {      // 3 m, as the dead-guard (NaN fails)
                    if (DC::Call<"npc-in-melee-with-player?">(g_rvNpc) == 1) {
                        net::engine::StopMeleeAction(SID("player"));
                        DC::Call<"npc-abort-melee-action">(g_rvNpc);
                        static StringId64 s_logged = 0;
                        if (s_logged != g_rvNpc) {
                            s_logged = g_rvNpc;
                            TO1_LOG("[grab] our melee on %016llX was stopped: the partner holds it\n", static_cast<unsigned long long>(g_rvNpc));
                        }
                    }
                    if (!otherFoe(pp)) DC::Call<"player-disable-melee">();
                    DC::Call<"player-disable-grab-melee-moves">();
                    DC::Call<"player-set-stealth-attack-cooldown">(SID("player"), 0.25f);
                }
            }
            if (deathStream && g_rvN > 0 && g_clock - g_rvLast > 0.1f) {   // re-stamp it (ApplyVictimPose drops poses > 250 ms old)
                const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(g_rvNpc));
                const uintptr_t ac = o ? Rd<uintptr_t>(o + 0x1B8) : 0;
                if (ac) NetSetRemoteVictimPose(ac, EnemyProcessId(o), o, g_rvN, g_rvT0, g_rvQ);
            }
            net::hooks::SetGuardedReplayEnemy(static_cast<uintptr_t>(DcManager::LookupObject(g_rvNpc)));
            DC::Call<"set-focusable-ignore/f">(g_rvNpc);   // our companion leaves an enemy in the partner's hands alone (lasts 1/30 s)
            // eased between the 30 Hz places, as the companion (TickRemoteBuddy); was the newest place raw: 30 Hz steps
            const Transform t = LOCATOR::GET_TRANSFORM(g_rvNpc);
            float at[3] = { t.Position.x, t.Position.y, t.Position.z }, rot[4];
            const float from[4] = { t.Rotation.x, t.Rotation.y, t.Rotation.z, t.Rotation.w };
            const float a = Dist3(at, g_rvPos) <= kGlideDistance ? (std::min)(1.0f, (dt > 0.0f ? dt : 1.0f / 60.0f) * 22.0f) : 1.0f;   // far: at once
            for (int i = 0; i < 3; ++i) at[i] += (g_rvPos[i] - at[i]) * a;
            posemap::NlerpShortest(from, g_rvRot, a, rot);
            LOCATOR::SET_OBJECT_LOCATOR(g_rvNpc, MEMORY::ALLOC_BOUND_FRAME(Vector3{ at[0], at[1], at[2] }, Quaternion{ rot[0], rot[1], rot[2], rot[3] }));
        }
    }

    void OnVictimPose(uint8_t senderSlot, const uint8_t* data, size_t size)
    {
        (void)senderSlot;
        if (!data || size < offsetof(CoopVictimPosePayload, q)) return;
        static CoopVictimPosePayload pkt;
        memcpy(&pkt, data, (std::min)(size, sizeof(pkt)));
        const int n = pkt.count;
        if (pkt.encEpoch != g_encEpoch || !pkt.npc || n <= 0 || n > kCoopPoseJoints || size < offsetof(CoopVictimPosePayload, q) + sizeof(uint32_t) * n) return;
        if (!coop::CombatPoseHasValidTransform(pkt.pos, pkt.rot)) return;
        for (float f : pkt.t0) if (!SaneNumber(f)) return;
        if (!g_victimOrder.Accept(pkt.seq)) return;
        if (!(pkt.pad & 1) && g_clock < g_copyIgnoredTill && OwnedHere(pkt.npc)) return;   // he is down: the strike that downed him is no grab, that enemy runs here
        if (!ENTITY::DOES_EXIST(pkt.npc) || IsPuppet(pkt.npc) || IsDead(pkt.npc)) return;
        const uintptr_t obj = static_cast<uintptr_t>(DcManager::LookupObject(pkt.npc));
        const uintptr_t ac = obj ? Rd<uintptr_t>(obj + 0x1B8) : 0;
        if (!ac) return;
        // A simultaneous live grab resolves to the host. Never override a local death stream.
        if (g_vpNpc == pkt.npc && (!g_vpIsGrab || (net::session::IsHost() && !(pkt.pad & 1)))) return;
        if (g_localGrabNpc == pkt.npc) {
            EndGrabStreamOn(pkt.npc);
            g_localGrabNpc = 0;
        }
        RefreshVictimLease(pkt.npc);
        if (pkt.pad & 1) g_rvDeadAt[pkt.npc] = g_clock;
        if (pkt.npc != g_rvNpc) {
            if (g_rvNpc) { RefreshVictimLease(g_rvNpc); SetEnemyMeleeBlocked(g_rvNpc, false); }
            if (pkt.npc == g_rxAnimNpc) StopRxEnemyAnim();
            g_rvNpc = pkt.npc;
            NetTakeVictimPoseApplied();
            // prevent starting a conflicting paired melee/grab on an enemy the partner already holds
            if (DC::Call<"npc-in-melee-with-player?">(pkt.npc) == 1) {
                net::engine::StopMeleeAction(SID("player"));
                DC::Call<"npc-abort-melee-action">(pkt.npc);
                TO1_LOG("[grab] our melee on %016llX was stopped: the partner holds it\n", static_cast<unsigned long long>(pkt.npc));
            }
            SetEnemyMeleeBlocked(pkt.npc, true);
        }
        PoseHeldEnemy(pkt);
        g_rvLast = g_clock;
        g_rvSeq = pkt.seq;
        g_rvSave = 0;
        if (n + downed::anim::kSaveWords <= kCoopPoseJoints && size >= offsetof(CoopVictimPosePayload, q) + sizeof(uint32_t) * (n + downed::anim::kSaveWords)) {
            memcpy(g_rvAp, &pkt.q[n], sizeof g_rvAp);
            const uint32_t word = pkt.q[n + 4], row = word & 0xFF;
            if (row >= 1 && row <= static_cast<uint32_t>(downed::anim::kSaveNum) && SaneNumber(g_rvAp[3]) && Dist3(g_rvAp, pkt.pos) < 6.0f) g_rvSave = word;   // the enemy leaves the anchor by up to 3 m; NaN: no
        }
    }

    // ------------------------------------------------------------------ combat animation streaming
    // On the partner's machine our enemies are copies with their AI off: they walk where ours
    // walk but never aim, shoot-animate, reload or take cover. HOST: up to kStreams enemies near
    // the partner's character are captured (one channel each) and their animation sent ~20 times
    // a second. An enemy keeps its channel until it dies or gets far away (no flipping between
    // enemies, which dropped copies back to "just walking"). PARTNER: each is replayed on its
    // copy (replay slots 2..5, own rig) and the copy is placed straight at the host enemy's
    // position and facing (smoothed) -- steering it on top of the replayed turns made it spin.
    namespace {
        constexpr int   kStreams = 10;                // 10 (was 8 since M3.75): 9 enemies + the companion per side, delegation cap kStreams - 1 = 9; on-screen enemies first
        constexpr int   kFirstStreamSlot = 2;         // replay slots 2..5 (old command streams, unused)
        // M3.75: enemies on the partner's screen come first, up to kViewRange away
        constexpr float kViewRange = 60.0f, kViewKeepRange = 70.0f;
        constexpr float kViewCos = 0.6f;               // ~53 deg off the camera's forward
        constexpr float kOffscreenSwap = 1.5f;         // off screen this long -> its channel may go to a seen enemy
        StringId64 g_csNpc[kStreams] = {};            // host: streamed on channel k
        float      g_csNextPick = 0.0f, g_csNextSend = 0.0f;
        uint32_t   g_csSeq = 0;  // global send order follows an NPC between combat slots
        uintptr_t  g_csObj[kStreams] = {};            // host: the game object captured on channel k
        uint32_t   g_csPid[kStreams] = {};            // host: its ProcessId -- constant when heap compaction moves the object
        float      g_csOffSince[kStreams] = {};       // host: off the partner's screen since (g_clock), -1 = on it
        StringId64 g_crNpc[kStreams] = {};            // partner: replayed in slot 2+k
        StringId64 g_crFade[kStreams] = {};           // its AI runs here again: the last pose fades out, the slot is busy until then
        float      g_crLast[kStreams] = {};
        uint32_t   g_crGen[kStreams] = {};            // g_rigLearnGen when the stream took channel k
        // received poses wait here for the play clock (posemap::StreamClock), about 50 ms, as the partner's body does
        struct CombatPlay : posemap::PoseQueue<8> {
            CoopVictimPosePayload s[8];
            uint32_t ms[8];
            uint32_t rxMs = 0;                        // NetAnimClockMs at the newest packet
            posemap::StreamPair pair;
        };
        CombatPlay g_crPlay[kStreams];
        posemap::StreamClock g_crClock;

        // "replayed" only once a streamed pose was actually written onto the copy -- until then
        // TickFollowers keeps moving it with npc-move-to (a copy on another rig never floats on the locator)
        bool IsCombatReplayed(StringId64 npc)
        {
            if (!npc) return false;
            for (int k = 0; k < kStreams; ++k) {
                if (g_crNpc[k] != npc) continue;
                long applied = 0;
                NetPeekCombatPoseStats(k, &applied, nullptr);
                return coop::ShouldDriveCombatLocator(applied);
            }
            return false;
        }

        // An enemy is dying: no combat pose may keep writing into it (either side's stream). fade = alive, its AI runs here from now on.
        void DropCombatPoseCaches(StringId64 npc, bool fade)
        {
            if (!npc) return;
            fade = fade && !IsDeadOrZeroHp(npc);
            for (int k = 0; k < kStreams; ++k) {
                if (g_crFade[k] == npc || (g_crNpc[k] == npc && !fade)) { NetClearRemoteCombatPose(k); g_crNpc[k] = g_crFade[k] = 0; }
                else if (g_crNpc[k] == npc) { NetFadeRemoteCombatPose(k); g_crFade[k] = npc; g_crNpc[k] = 0; }
                if (g_csNpc[k] == npc) { NetSetCombatPoseObj(k, 0); g_csNpc[k] = 0; g_csObj[k] = 0; g_csPid[k] = 0; }
            }
        }

        // an enemy the partner watches on one of our combat-pose channels just died here. Its death goes on
        // through the victim-pose stream (as an execution does) and its kill is held until that pose settles, so the
        // partner's copy -- AI off on their side: host-owned on the client, client-owned on the host -- plays this
        // death and then ragdolls from it (ApplyDeath), instead of npc-die's generic default death.
        bool StartDeathStream(StringId64 npc, const char* why)
        {
            if (!npc || npc == g_vpNpc || !VictimChannelFree() || npc == g_localBuddySid || !net::session::IsRunning()) return false;
            if (BossIgcHolds(npc)) return false;       // merge: a Rat King form in our cinematic: the partner forces its own
            if (net::session::IsHost() && g_clientOwnedHost.count(npc) != 0) return false;   // the client's AI owns it
            const auto kn = g_known.find(npc);
            if (kn != g_known.end() && kn->second.dead) return false;                       // kill already sent
            int k = 0;
            while (k < kStreams && g_csNpc[k] != npc) ++k;
            if (k == kStreams) return false;
            const uintptr_t obj = static_cast<uintptr_t>(DcManager::LookupObject(npc));
            if (!obj) return false;
            if (g_vpNpc) {                             // as a grab does (TickLocalGrab)
                const StringId64 dying = g_vpNpc;
                NetSetVictimCaptureObj(0);
                g_vpNpc = 0;
                SendKillNow(dying, "another kill followed at once");
            }
            coop::loot::OnLocalEnemyDied(npc);         // as TickDamage does: the drop roll goes out before the kill
            DropCombatPoseCaches(npc);
            g_vpNpc = npc;
            g_vpIsGrab = false;
            ResetVictimTiming();
            g_vpShotDeath = true;
            NetSetVictimCaptureObj(obj, EnemyProcessId(obj));
            return true;
        }

        void TickCombatStream()
        {
            // a streamed enemy that just died: its death pose goes on to the partner (one victim stream at a time)
            for (int k = 0; k < kStreams && VictimChannelFree(); ++k)   // was !g_vpNpc
                if (g_csNpc[k] && IsDead(g_csNpc[k])) StartDeathStream(g_csNpc[k], "a streamed enemy died");
            const bool isHost = net::session::IsHost();
            const bool hasLocalBuddy = g_localBuddySid != 0 && ENTITY::DOES_EXIST(g_localBuddySid) && !IsDead(g_localBuddySid);
            if (!net::session::IsConnected() || (!isHost && g_clientOwnedLocal.empty() && !hasLocalBuddy)) {
                for (int k = 0; k < kStreams; ++k) if (g_csNpc[k]) { NetSetCombatPoseObj(k, 0); g_csNpc[k] = 0; g_csObj[k] = 0; g_csPid[k] = 0; }
                return;
            }
            // a punch / grab stream let an enemy go: pick now, not up to 0.5 s later (the partner's copy stood idle until then)
            static StringId64 s_vp = 0, s_rv = 0;
            if ((s_vp && s_vp != g_vpNpc) || (s_rv && s_rv != g_rvNpc)) g_csNextPick = 0.0f;
            s_vp = g_vpNpc;
            s_rv = g_rvNpc;
            if (g_clock >= g_csNextPick) {
                g_csNextPick = g_clock + 0.5f;
                StringId64 mate = 0;
                const NetPlayer* mateP = nullptr;
                for (NetPlayer& p : NetPlayers::Remotes()) if (p.spawned && p.npcSid && ENTITY::DOES_EXIST(p.npcSid)) { mate = p.npcSid; mateP = &p; break; }
                Vector3 mp{};
                if (mate) mp = LOCATOR::GET_TRANSFORM(mate).Position;
                auto dist2 = [&](StringId64 npc) {
                    const Transform t = LOCATOR::GET_TRANSFORM(npc);
                    const float dx = t.Position.x - mp.x, dy = t.Position.y - mp.y, dz = t.Position.z - mp.z;
                    return dx * dx + dy * dy + dz * dz;
                };
                // M3.75: which enemies are on the partner's screen. Their camera position and
                // rotation come with every state packet (PlayerNetState.camPos / camRot); an
                // enemy within kViewRange whose chest is inside the view cone counts as seen.
                bool haveCam = false;
                float cp[3] = {}, cf[3] = {};
                if (mateP) {
                    const PlayerNetState& st = mateP->stateNew;
                    const float q[4] = { st.camRotX, st.camRotY, st.camRotZ, st.camRotW };
                    const float ql = q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3];
                    if (std::isfinite(st.camPosX) && std::isfinite(st.camPosY) && std::isfinite(st.camPosZ) && ql > 0.9f && ql < 1.1f) {
                        cp[0] = st.camPosX; cp[1] = st.camPosY; cp[2] = st.camPosZ;
                        cf[0] = 2.0f * (q[0] * q[2] + q[3] * q[1]);           // rotate (0,0,1) by the camera quaternion
                        cf[1] = 2.0f * (q[1] * q[2] - q[3] * q[0]);
                        cf[2] = 1.0f - 2.0f * (q[0] * q[0] + q[1] * q[1]);
                        haveCam = true;
                    }
                }
                auto onScreen = [&](StringId64 npc) {
                    if (!haveCam) return false;
                    const Transform t = LOCATOR::GET_TRANSFORM(npc);
                    const float v[3] = { t.Position.x - cp[0], t.Position.y + 1.0f - cp[1], t.Position.z - cp[2] };
                    const float d = std::sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2]);
                    if (d < 0.5f) return true;
                    if (d > kViewRange) return false;
                    return (v[0] * cf[0] + v[1] * cf[1] + v[2] * cf[2]) / d > kViewCos;
                };
                // pick score: on screen first (any distance up to kViewRange), then dogs, then the
                // nearest others within kPickRange. Lower is better; < 0 = not wanted.
                // in No Return our melee / grab target rides a combat-pose channel, first in line
                const bool legacyMelee = coop::ShouldSendLegacyMeleeAnim(coop::InNoReturn());
                const StringId64 meleeNpc = legacyMelee ? 0 : g_txAnimNpc;
                float pickR, keepR;                                     // a No Return arena is streamed whole
                coop::CombatStreamRanges(coop::InNoReturn() && !coop::InNoReturnHub(), pickR, keepR);
                auto score = [&](StringId64 npc) {
                    if (meleeNpc && npc == meleeNpc) return 0.0f;
                    const float d2 = dist2(npc);
                    if (onScreen(npc)) return d2 * 0.05f;
                    if (d2 > pickR * pickR) return -1.0f;
                    return d2 * (IsDog(npc) ? 0.25f : 1.0f);
                };
                // drop the ones that died, left, went far, or a melee / execution stream took over
                for (int k = 0; k < kStreams; ++k) {
                    const StringId64 n = g_csNpc[k];
                    if (!n) continue;
                    // follow the enemy's current game object (the game swaps it now and then;
                    // the capture stopped and the partner saw a frozen pose)
                    {
                        const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(n));
                        const uint32_t pid = o ? EnemyProcessId(o) : 0;
                        if (coop::wavecopy::RebindCapture(g_csObj[k], g_csPid[k], o, pid)) {
                            // Heap compaction keeps the pose. A respawn can reuse the address with a new ProcessId.
                            const bool moved = coop::pidtrack::Classify(g_csObj[k], g_csPid[k], o, pid) == coop::pidtrack::Verdict::Relocated;
                            g_csObj[k] = o;
                            g_csPid[k] = pid;
                            NetSetCombatPoseObj(k, o, pid, moved);
                        }
                    }
                    const bool seen = mate && ENTITY::DOES_EXIST(n) && onScreen(n);
                    if (seen) g_csOffSince[k] = -1.0f;
                    else if (g_csOffSince[k] < 0.0f) g_csOffSince[k] = g_clock;
                    const float keep = seen ? (std::max)(kViewKeepRange, keepR) : keepR;
                    const bool isOurBuddy = hasLocalBuddy && n == g_localBuddySid;
                    const bool wrongOwner = !isOurBuddy && (isHost ? (g_clientOwnedHost.count(n) != 0) : (g_clientOwnedLocal.count(n) == 0));
                    if (!mate || !ENTITY::DOES_EXIST(n) || IsDead(n) || wrongOwner || (legacyMelee && n == g_txAnimNpc) || n == g_vpNpc || n == g_rvNpc
                        || (!isOurBuddy && isHost && n != meleeNpc && dist2(n) > keep * keep)) {
                        NetSetCombatPoseObj(k, 0);
                        g_csNpc[k] = 0;
                        g_csObj[k] = 0; g_csPid[k] = 0;
                    }
                }
                if (mate) {
                    // the best candidates not streamed yet
                    std::vector<std::pair<float, StringId64>> cands;
                    if (hasLocalBuddy) {
                        bool taken = false;
                        for (StringId64 n : g_csNpc) if (n == g_localBuddySid) taken = true;
                        if (!taken) cands.push_back({ -1.0f, g_localBuddySid });   // always stream our AI companion
                    }
                    if (isHost) {
                        for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                            if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDead(npc)) continue;
                            if (g_clientOwnedHost.count(npc) != 0) continue;   // client streams this one
                            if ((legacyMelee && npc == g_txAnimNpc) || npc == g_vpNpc || npc == g_rvNpc) continue;
                            bool taken = false;
                            for (StringId64 n : g_csNpc) if (n == npc) taken = true;
                            if (taken) continue;
                            const float sc = score(npc);
                            if (sc >= 0.0f) cands.push_back({ sc, npc });
                        }
                    } else {
                        // stream every client-owned enemy's 30 Hz pose back to the host
                        for (StringId64 npc : g_clientOwnedLocal) {
                            if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDead(npc)) continue;
                            if ((legacyMelee && npc == g_txAnimNpc) || npc == g_vpNpc || npc == g_rvNpc) continue;
                            bool taken = false;
                            for (StringId64 n : g_csNpc) if (n == npc) taken = true;
                            if (taken) continue;
                            cands.push_back({ dist2(npc), npc });
                        }
                    }
                    // a grabbed enemy can drop out of FEDRA::GET_ALL_ENEMIES(); it still gets its channel,
                    // taking the one off the partner's screen longest (or the last one) when none is free.
                    const StringId64 execStreamNpc = meleeNpc;
                    if (execStreamNpc && execStreamNpc != g_vpNpc && ENTITY::DOES_EXIST(execStreamNpc) && !IsDead(execStreamNpc) && !IsPuppet(execStreamNpc)) {
                        bool taken = false, listed = false;
                        for (StringId64 n : g_csNpc) if (n == execStreamNpc) taken = true;
                        for (const auto& c : cands) if (c.second == execStreamNpc) listed = true;
                        if (!taken) {
                            if (!listed) cands.push_back({ 0.0f, execStreamNpc });
                            bool freeSlot = false;
                            for (StringId64 n : g_csNpc) if (!n) freeSlot = true;
                            if (!freeSlot) {
                                int drop = g_csNpc[kStreams - 1] == g_localBuddySid ? kStreams - 2 : kStreams - 1;   // never our companion's
                                for (int k = 0; k < kStreams; ++k)
                                    if (g_csNpc[k] != g_localBuddySid && g_csOffSince[k] >= 0.0f && (g_csOffSince[drop] < 0.0f || g_csOffSince[k] < g_csOffSince[drop])) drop = k;
                                NetSetCombatPoseObj(drop, 0);
                                g_csNpc[drop] = 0; g_csObj[drop] = 0; g_csPid[drop] = 0;
                            }
                        }
                    }
                    std::sort(cands.begin(), cands.end());
                    size_t ci = 0;
                    auto assign = [&](int k, StringId64 npc) {
                        g_csNpc[k] = npc;
                        g_csOffSince[k] = onScreen(npc) ? -1.0f : g_clock;
                        g_csObj[k] = static_cast<uintptr_t>(DcManager::LookupObject(npc));
                        g_csPid[k] = g_csObj[k] ? EnemyProcessId(g_csObj[k]) : 0;
                        NetSetCombatPoseObj(k, g_csObj[k], g_csPid[k]);
                    };
                    // free channels first
                    for (int k = 0; k < kStreams && ci < cands.size(); ++k)
                        if (!g_csNpc[k]) assign(k, cands[ci++].second);
                    // then an on-screen enemy without a stream takes the channel of one that has
                    // been off the partner's screen for a while (not at once: no flip-flopping)
                    for (; ci < cands.size(); ++ci) {
                        if (!onScreen(cands[ci].second)) continue;
                        int worst = -1;
                        for (int k = 0; k < kStreams; ++k)
                            if (g_csNpc[k] && g_csNpc[k] != g_localBuddySid && g_csOffSince[k] >= 0.0f && g_clock - g_csOffSince[k] > kOffscreenSwap
                                && (worst < 0 || g_csOffSince[k] < g_csOffSince[worst])) worst = k;
                        if (worst < 0) break;
                        NetSetCombatPoseObj(worst, 0);
                        assign(worst, cands[ci].second);
                    }
                }
            }
            const float now = net::session::Now();   // real time: the partner's clock may run while ours is slow
            if (now < g_csNextSend) return;
            g_csNextSend = now + 1.0f / 30.0f;       // 30 Hz (was 15); interpolated on the partner by packet stamps
            const uint32_t sendMs = NetAnimClockMs();
            for (int k = 0; k < kStreams; ++k) {
                if (!g_csNpc[k] || (g_csNpc[k] == g_localBuddySid && coop::ScoreScreenPose())) continue;
                // the finished pose (works whatever animations the partner's copy has loaded --
                // cover / peek / aim sets are only loaded once an enemy's own AI is in combat)
                static float q[kCoopPoseJoints][4];
                float t0[3];
                int n = 0;
                if (!NetGetCombatPose(k, &n, t0, q)) continue;
                static CoopVictimPosePayload pkt;
                pkt.npc = g_csNpc[k];
                pkt.seq = ++g_csSeq;
                pkt.encEpoch = g_encEpoch;
                const Transform t = LOCATOR::GET_TRANSFORM(g_csNpc[k]);
                pkt.pos[0] = t.Position.x; pkt.pos[1] = t.Position.y; pkt.pos[2] = t.Position.z;
                pkt.rot[0] = t.Rotation.x; pkt.rot[1] = t.Rotation.y; pkt.rot[2] = t.Rotation.z; pkt.rot[3] = t.Rotation.w;
                pkt.count = static_cast<uint16_t>(n);
                pkt.pad = static_cast<uint16_t>(sendMs);
                memcpy(pkt.t0, t0, sizeof t0);
                for (int j = 0; j < n; ++j) pkt.q[j] = PackPoseQuat(q[j]);
                net::session::SendCoopCombatPose(&pkt, offsetof(CoopVictimPosePayload, q) + sizeof(uint32_t) * n);
            }
        }

        void StopRxCombat(int k)
        {
            if (!g_crNpc[k] && !g_crFade[k]) return;
            NetClearRemoteCombatPose(k);
            g_crNpc[k] = g_crFade[k] = 0;
        }

        void TickRxCombat()
        {
            for (int k = 0; k < kStreams; ++k) {
                if (g_crFade[k] && (!NetCombatPoseFading(k) || !ENTITY::DOES_EXIST(g_crFade[k]) || IsDeadOrZeroHp(g_crFade[k]))) StopRxCombat(k);
                const StringId64 n = g_crNpc[k];
                if (!n) continue;
                if (!ENTITY::DOES_EXIST(n)) { StopRxCombat(k); continue; }
                if (IsDeadOrZeroHp(n)) { StopRxCombat(k); continue; }
                if (n == g_rxAnimNpc || n == g_rvNpc || n == g_localGrabNpc) { StopRxCombat(k); continue; }
                const bool isBuddySlot = (n == g_remoteBuddyCopySid && g_remoteBuddyAlive);
                if (!isBuddySlot && !coop::ShouldAcceptCombatPose(net::session::IsHost(), g_clientOwnedHost.count(n) != 0, g_clientOwnedLocal.count(n) != 0)) {
                    StopRxCombat(k);
                    continue;
                }
                long applied = 0, rigSkips = 0;
                NetPeekCombatPoseStats(k, &applied, &rigSkips);
                if (coop::ShouldRejectCombatRigMismatch(applied, rigSkips)) {
                    // skips counted while the sender's rig was still unknown here (a rig was learned since the stream began
                    // client 15:05:50: 6C81F0DBA0EA3588 rejected 7 ms after rig 69 was learned -> native locomotion for 27 s) prove nothing: retried
                    const bool stale = g_crGen[k] != g_rigLearnGen;
                    if (!stale && g_crRigMismatch.insert(n).second)
                        TO1_LOG("[enemies] WARNING: %016llX has another body here than on the partner's PC: it moves on its own\n", static_cast<unsigned long long>(n));
                    StopRxCombat(k);
                    continue;
                }
                if (g_clock - g_crLast[k] > 1.5f) StopRxCombat(k);   // was 0.6 s: hiccups dropped the pose
            }
        }

        void ShowCombatPose(int k, StringId64 npc, const CoopVictimPosePayload& pkt, bool shown, float alpha)   // moved from OnCombatPose
        {
            const int n = pkt.count;
            const uintptr_t obj = static_cast<uintptr_t>(DcManager::LookupObject(npc));
            const uintptr_t ac = obj ? Rd<uintptr_t>(obj + 0x1B8) : 0;
            if (!ac) return;
            if (NetLearnEnemyRig(obj)) { g_crRigMismatch.clear(); ++g_rigLearnGen; }   // gen
            static float q[kCoopPoseJoints][4];
            for (int j = 0; j < n; ++j) UnpackPoseQuat(pkt.q[j], q[j]);
            NetSetRemoteCombatPose(k, ac, EnemyProcessId(obj), obj, n, pkt.t0, q, alpha);
        }

        // once per frame, before anything places a copy: the play clock one frame on, then root AND joints of every streamed copy at
        // the same moment of the owner's time
        void TickCombatPlayout(float dt)
        {
            const uint32_t now = NetAnimClockMs();
            const double play = g_crClock.Advance(now, dt);
            g_remoteBuddySpeed = -1.0f;
            for (int k = 0; k < kStreams; ++k) {
                const StringId64 npc = g_crNpc[k];
                if (!npc) continue;
                CombatPlay& c = g_crPlay[k];
                for (; c.n > 0 && c.pair.Due(play); c.Pop()) {
                    const CoopVictimPosePayload& s = c.s[c.first];
                    const bool shown = c.pair.shown;
                    c.pair.Take(c.ms[c.first], s.pos, s.rot);
                    ShowCombatPose(k, npc, s, shown, c.pair.Alpha(play));
                }
                if (!c.pair.shown) continue;
                const float u = c.pair.Alpha(play);
                NetSetCombatPairAlpha(k, u);
                if (now - c.rxMs > 150) continue;                      // quiet: the host's position stream places it again
                const auto& p = c.pair;
                if (npc == g_remoteBuddyCopySid) {
                    for (int i = 0; i < 3; ++i) g_remoteBuddyPos[i] = p.pos[0][i] + (p.pos[1][i] - p.pos[0][i]) * u;
                    posemap::NlerpShortest(p.rot[0], p.rot[1], u, g_remoteBuddyRot);
                    g_remoteBuddySpeed = p.Speed();
                }
                else if (const auto it = g_followers.find(npc); it != g_followers.end() && npc != g_rvNpc) {
                    Follower& f = it->second;
                    memcpy(f.fromPos, p.pos[0], sizeof f.fromPos);
                    memcpy(f.targetPos, p.pos[1], sizeof f.targetPos);
                    f.fromYaw = YawOf(Quaternion{ p.rot[0][0], p.rot[0][1], p.rot[0][2], p.rot[0][3] });
                    f.targetYaw = YawOf(Quaternion{ p.rot[1][0], p.rot[1][1], p.rot[1][2], p.rot[1][3] });
                    f.pairU = u;
                    for (int i = 0; i < 3; ++i) f.runStep[i] = p.pos[1][i] - p.pos[0][i];
                    f.runSpeed = p.Speed();
                    f.runAt = g_clock;
                    f.hostSpeed = p.Speed();
                }
            }
        }

        // ------------------------------------------------------------------ boss cinematics
        // The Rat King's split (ss-med-ratking-igc-split-1) and death (ss-t2r-med-ratking-igc-death-1) cinematics run as
        // separate state scripts on each PC. Both leave their wait state C36C899CECD188E2 only on the damage event
        // 17635CC65F7FDD2E (raised only on the attack-message path, exe+497AB0 from Npc_HandleMessage), and the death one
        // also needs the boss under 2 health at that moment (invincibility mode 1 floors it at 1). SET_HEALTH raises no
        // event, and a remote kill's npc-die fires 'npc-died, on which the death script goes straight to 'complete: no
        // F4007754E59884EE death animation, no finisher camera, and ss-boss-manager-1 then waits forever for
        // DB79B6D5517A8F38, which only that camera track broadcasts (no fade-out, no 'run-complete). So the PC whose
        // cinematic reaches its animation tells the partner, whose own copy is forced from the wait state into the
        // same start state (force-state-change, as the split script itself does for this process).
        constexpr float kBossForceSec = 20.0f;     // the start state returns to the wait state when no finisher spot is found: re-forced until then
        float g_bossPollNext = 0.0f;

        StringId64 BossIgcState(const BossIgc& b)  // entity-exists? first: get-script-state on a missing process is a script error
        {
            return ENTITY::DOES_EXIST(b.proc) ? static_cast<StringId64>(DC::Call<"get-script-state">(b.proc)) : 0;
        }

        void ForceBossIgc(int i, const char* why)
        {
            BossIgcRt& r = g_bossIgc[i];
            if (r.forceUntil < 0.0f)
                TO1_LOG("[boss] %016llX: %s -> forcing our own cinematic into %016llX\n",
                    static_cast<unsigned long long>(kBossIgc[i].proc), why, static_cast<unsigned long long>(kBossIgc[i].start));
            r.forceUntil = g_clock + kBossForceSec;
            r.nextForce = 0.0f;
        }

        // A partner's kill of the Rat King (or the host stream saying dead): our own death cinematic carries it out --
        // its die track calls character-set-invincibility(0) + npc-die two frames into E5A2 -- so the death animation,
        // the finisher camera and the run end play here too. ApplyDeath only if it is still alive kBossForceSec + 5 s on.
        bool DeferBossDeath(StringId64 npc)
        {
            if (npc != kBossRk) return false;
            const BossIgc& b = kBossIgc[kIgcDeath];
            const StringId64 s = BossIgcState(b);
            if (!s || s == kStComplete) return false;
            if (InPair(s, b.wait)) ForceBossIgc(kIgcDeath, "the partner's kill arrived first");
            if (g_bossDeathNpc != npc)
                TO1_LOG("[boss] partner killed %016llX -> our own death cinematic kills it (state %016llX)\n",
                    static_cast<unsigned long long>(npc), static_cast<unsigned long long>(s));
            g_bossDeathNpc = npc;
            g_bossDeathAt = g_clock;
            return true;
        }

        void TickBossIgc()
        {
            if (g_clock < g_bossPollNext) return;
            g_bossPollNext = g_clock + 1.0f / 30.0f;
            if (g_bossDeathNpc) {
                if (!ENTITY::DOES_EXIST(g_bossDeathNpc) || IsDead(g_bossDeathNpc)) g_bossDeathNpc = 0;
                else if (g_clock - g_bossDeathAt > kBossForceSec + 5.0f) {
                    const StringId64 npc = g_bossDeathNpc;
                    g_bossDeathNpc = 0;
                    TO1_LOG("[boss] %016llX still alive %.0f s after the partner's kill -> killed directly\n",
                        static_cast<unsigned long long>(npc), kBossForceSec + 5.0f);
                    ApplyDeath(npc);
                }
            }
            if (!g_encEpoch || !ENTITY::DOES_EXIST(kBossRk)) return;   // only the Rat King fight has these processes
            for (int i = 0; i < kBossIgcN; ++i) {
                const BossIgc& b = kBossIgc[i];
                BossIgcRt& r = g_bossIgc[i];
                const StringId64 s = BossIgcState(b);
                if (InPair(s, b.play) && !InPair(r.state, b.play)) {          // our cinematic's animation starts now
                    for (StringId64 n : b.npcs) {
                        for (int k = 0; k < kStreams; ++k) if (g_crNpc[k] == n) StopRxCombat(k);
                        if (n && ENTITY::DOES_EXIST(n))
                            if (const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(n))) ClearGuardedEnemy(o, EnemyProcessId(o));
                    }
                    r.forceUntil = -1.0f;
                    const CoopBossIgcEvent e{ g_encEpoch, b.proc, b.start };
                    net::session::SendEvent(NEVT_COOP_BOSS_IGC, e);
                    TO1_LOG("[boss] %016llX: our cinematic plays (%016llX) -> partner told, no stream poses its NPCs until it ends\n",
                        static_cast<unsigned long long>(b.proc), static_cast<unsigned long long>(s));
                }
                r.state = s;
                if (r.forceUntil < 0.0f) continue;
                if (!s || s == kStComplete || InPair(s, b.play) || g_clock > r.forceUntil) {
                    if (g_clock > r.forceUntil)
                        TO1_LOG("[boss] %016llX: still in %016llX after %.0f s of forcing -> left to the game\n",
                            static_cast<unsigned long long>(b.proc), static_cast<unsigned long long>(s), kBossForceSec);
                    r.forceUntil = -1.0f;
                    continue;
                }
                if (InPair(s, b.wait) && g_clock >= r.nextForce) {
                    r.nextForce = g_clock + 0.5f;                            // the start state spends 0.3 s before it falls back to the wait state
                    if (i == kIgcDeath && ENTITY::DOES_EXIST(kBossSs3) && !IsDead(kBossSs3))
                        DC::Call<"set-boolean">(0x4F642E7F45BAFC88ull, 1ull, b.proc);   // as its trigger handler: rider still on -> AA0E removes both stalkers
                    DC::Call<"force-state-change">(b.proc, b.start);
                }
            }
        }
    }

    void OnCombatPose(uint8_t senderSlot, const uint8_t* data, size_t size)
    {
        (void)senderSlot;
        if (!data || size < offsetof(CoopVictimPosePayload, q)) return;
        static CoopVictimPosePayload pkt;
        memcpy(&pkt, data, (std::min)(size, sizeof(pkt)));
        const int n = pkt.count;
        if (pkt.encEpoch != g_encEpoch || !pkt.npc || n <= 0 || n > kCoopPoseJoints || size < offsetof(CoopVictimPosePayload, q) + sizeof(uint32_t) * n) return;
        if (!coop::CombatPoseHasValidTransform(pkt.pos, pkt.rot)) return;
        for (float f : pkt.t0) if (!SaneNumber(f)) return;
        // partner's friendly AI companion rides the same 30 Hz CoopCombatPose channel -> remap to our visual copy
        const bool isRemoteBuddy = g_remoteBuddyAlive && g_remoteBuddySenderSid && pkt.npc == g_remoteBuddySenderSid;
        if (isRemoteBuddy) {
            if (!g_combatOrder[pkt.npc].Accept(pkt.seq)) return;
            if (coop::CombatPoseHasValidTransform(pkt.pos, pkt.rot)) {
                memcpy(g_remoteBuddyPos, pkt.pos, sizeof(g_remoteBuddyPos));
                memcpy(g_remoteBuddyRot, pkt.rot, sizeof(g_remoteBuddyRot));
                g_remoteBuddyHavePos = true;
            }
            if (!g_remoteBuddyCopySid || !ENTITY::DOES_EXIST(g_remoteBuddyCopySid) || IsDeadOrZeroHp(g_remoteBuddyCopySid)) return;
        }
        const StringId64 targetNpc = isRemoteBuddy ? g_remoteBuddyCopySid : pkt.npc;
        if (!isRemoteBuddy) {
            if (!ENTITY::DOES_EXIST(targetNpc) || IsDeadOrZeroHp(targetNpc) || IsPuppet(targetNpc)) return;
            if (targetNpc == g_rxAnimNpc || targetNpc == g_localGrabNpc) return;
            if (BossIgcHolds(targetNpc)) {                 // our own boss cinematic animates it; keep the delegation lease alive
                if (const auto f = g_followers.find(targetNpc); f != g_followers.end()) f->second.lastSeen = g_clock;
                return;
            }
            if (!coop::ShouldAcceptCombatPose(net::session::IsHost(), g_clientOwnedHost.count(targetNpc) != 0, g_clientOwnedLocal.count(targetNpc) != 0)) return;
            if (!g_combatOrder[pkt.npc].Accept(pkt.seq)) return;
            if (targetNpc == g_rvNpc) {                    // was dropped until the 0.5 s hold ran out
                const auto o = coop::OwnerPoseOnHeld(g_rvDeadAt.count(targetNpc) != 0, g_clock - g_rvLast);
                if (o == coop::OwnerPose::Pose) PoseHeldEnemy(pkt);
                if (o != coop::OwnerPose::TakeOver) return;
                g_rvLast = -100.0f;                        // TickRxVictimPose lets go this frame; this packet takes a combat channel
            }
        }
        // the pose packet carries the owner's transform at 30 Hz.
        if (!isRemoteBuddy && coop::CombatPoseHasValidTransform(pkt.pos, pkt.rot)) {
            const auto [at, fresh] = g_followers.try_emplace(targetNpc);
            Follower& f = at->second;
            if (fresh) f.hostArmed = WeaponInHand(targetNpc);   // as it is, until the first position packet says how it is there
            if (g_hostClaimed.insert(targetNpc).second) f.claimedAt = g_clock;   // as OnHostState: whichever packet comes first
            if (f.haveTarget) {
                const float age = g_clock - f.lastSeen;
                if (age > 0.02f && age < 1.0f) {
                    const float dx = pkt.pos[0] - f.targetPos[0], dz = pkt.pos[2] - f.targetPos[2];
                    const float v = std::sqrt(dx * dx + dz * dz) / age;
                    f.hostSpeed = f.hostSpeed * 0.5f + v * 0.5f;
                }
            }
            SetFollowTarget(f, pkt.pos, false);
            f.targetYaw = YawOf(Quaternion{ pkt.rot[0], pkt.rot[1], pkt.rot[2], pkt.rot[3] });
            f.lastSeen = g_clock;
            f.haveTarget = true;
        }
        if (g_crRigMismatch.count(targetNpc)) return;                      // keep the slot for an enemy that fits
        int k = -1;
        for (int i = 0; i < kStreams; ++i) if (g_crNpc[i] == targetNpc) { k = i; break; }
        if (k < 0) {
            for (int i = 0; i < kStreams; ++i) if (!g_crNpc[i] && (k < 0 || (g_crFade[k] && !g_crFade[i]))) k = i;   // a fading one only if none is free
            if (k < 0) return;
            StopRxCombat(k);
            g_crNpc[k] = targetNpc;
            g_crGen[k] = g_rigLearnGen;
            NetTakeCombatPoseApplied(k);
            g_crPlay[k].n = 0;
            g_crPlay[k].pair = {};
            { long skip[3]; NetTakeCombatPoseSkips(k, skip); }
        }
        const uintptr_t obj = static_cast<uintptr_t>(DcManager::LookupObject(targetNpc));
        if (!(obj ? Rd<uintptr_t>(obj + 0x1B8) : 0)) return;
        CombatPlay& c = g_crPlay[k];                                    // TickCombatPlayout shows it when its time comes
        const int i = c.Append();
        memcpy(&c.s[i], &pkt, sizeof pkt);
        c.rxMs = NetAnimClockMs();
        c.ms[i] = g_crClock.Receive(pkt.pad, c.rxMs);
        g_crLast[k] = g_clock;
    }

    // ---------------------------------------------------------------------- 2-player aggro split (host)
    // An enemy that knows the host's real Player never picks the partner's puppet itself (exe+6D2220 / exe+6D2650: every
    // non-Player target costs FLT_MAX), so enemies ran past a clear partner to chase the host. The host decides per
    // alerted enemy (coop::aggro::DecideAggroTarget) and steers it with retail natives only:
    //   npc-force-target   exe+6388A0  (npc, target)   -> [ctrl(+0x3060)+0x20] = target handle; 0 -> null handle (cleared)
    //   npc-prefer-target  exe+644C10  (npc, target)   -> [ctrl+0x30] = target name id; 0 -> 0 (cleared)
    //   npc-make-aware-of  exe+641130  (npc, target, int level, x)  so the forced target is one its perception knows
    //   npc-get-awareness  exe+638FF0  (npc, target)   -> int level (0 = unaware)
    //   npc-get-target     exe+63B8E0  (npc)           -> the target's name id (0 = none)
    //   npc-in-melee-with-player?  exe+63E390 (npc)    -> in melee with the local (host) player
    namespace {
        struct AggroState {
            coop::aggro::AggroTarget target = coop::aggro::AggroTarget::NativeHost;
            float lastSwapAt = -100.0f;
            float quickSwapAt = -100.0f;                   // last side change within kAggroSettleSec of the one before
            float lastApplyAt = -100.0f;
            float lastPartnerHitAt = -100.0f;
            float noDelegateUntil = -100.0f;               // H4: a lease that expired is not handed to the client again before this
            float capForcedAt = -100.0f;                   // last npc-force-target onto the copy above the delegation cap
            float foeUntil = -100.0f;                      // FoeSide hold: this side runs it while it fights a character
            int8_t foeSide = 0;                            // 1 the partner's side, -1 ours
            bool  foeBuddy = false;                        // it fought our copy of the partner's companion
            bool  foeForced = false;                       // npc-force-target onto our companion (released when the hold ends)
            coop::ReactHold react;
            float holdLogged = -1.0f;                      // react.since of the last hold in the log
        };
        constexpr float kClientLeaseSec = 3.0f;            // H4: a delegated enemy with no client pose for this long is taken back
        constexpr float kFirstPoseSec = 1.5f;              // ... and one the client never sent any pose of (it does not have it)
        constexpr float kRedelegateSec = 10.0f;
        std::unordered_map<StringId64, AggroState> g_aggro;
        int   g_aggroSwaps = 0;
        // ss-wave-manager-1 (ss-wave-manager lambda 7AE0) holds every alive wave enemy at its scripted awareness level of the LOCAL
        // 'player while the float timer A929 > 0 (helper 6932BC7439D3BB31 = get-float > 0): on the host only of the host, so a wave hunts him
        constexpr StringId64 kWmMgr   = SID("ss-wave-manager-1");       // 0FCC25C0CB675047
        constexpr StringId64 kWmTimer = 0xA9297DB4F1A30CF7ull;
        // ss-wave-manager-infected-zoner-1 (dc ss-wave-manager-infected-zoner lambda 60; 'active only while ss-wave-manager-1 int
        // 30BFAD05B9FB096E, the wave faction, is 3 = infected) zones every new wave enemy ONCE with npc-set-zone-center-object-and-radius-and-
        // height(npc, 'player, float C67D1E527661BE4C = 17 then 12 m, float 319CBA554429A375 = 3.5 m): on the host the whole horde roams
        // within 12-17 m of the HOST and drifts away from the partner. Zone record = npc +0x4950 (exe+5DE670: +0x70 radius, +0x80 the centre
        // object's +0xC0 name, +0x88 kind 4 = centre object, 0 = region). A host-run one nearer the partner's copy gets its zone moved onto
        // the copy (coop::aggro::ZoneOnPartner) and back; region zones (cheat search) and cleared zones are never touched.
        constexpr StringId64 kZoner = 0x1BC9210B2454933Bull;                // SID("ss-wave-manager-infected-zoner-1")
        constexpr StringId64 kZonerRadius = 0xC67D1E527661BE4Cull, kZonerHeight = 0x319CBA554429A375ull;
        constexpr uintptr_t kNpcZone = 0x4950;
        std::unordered_map<StringId64, float> g_zoneMovedAt;                // enemies whose zone we moved -> g_clock of the last move
        // the copy has no scent trail (g_ScentMgr exe+3DDCDF0 updates one slot per real player, the dog sensor exe+5D61A0 takes
        // only Player-class characters): an idle host dog never smelled the partner. The copy's last 20 s of positions stand in.
        constexpr int kCopyTrailN = 40;                                     // one point per 0.5 s TickAggroSplit pass
        float g_copyTrail[kCopyTrailN * 3] = {};
        int g_copyTrailN = 0, g_copyTrailHead = 0;
        std::unordered_map<StringId64, float> g_dogSniffAt;

        bool ZoneParams(float& radius, float& height)   // the zoner's own radius / height (what it passes for 'player)
        {
            if (!ENTITY::DOES_EXIST(kZoner)) return false;
            radius = floatFromUint64(DC::Call<"get-float">(kZonerRadius, kZoner));
            height = floatFromUint64(DC::Call<"get-float">(kZonerHeight, kZoner));
            return radius > 1.0f && radius < 100.0f && height > 0.0f && height < 50.0f;   // NaN fails
        }

        // partner gone / encounter over: zones still on the copy follow our player again
        void RestoreZonesToHost()
        {
            float radius = 0.0f, height = 0.0f;
            const uintptr_t hp = g_zoneMovedAt.empty() ? 0 : static_cast<uintptr_t>(DcManager::LookupObject(SID("player")));
            const uint64_t hostName = hp ? Rd<uint64_t>(hp + 0xC0) : 0;
            if (hostName && ZoneParams(radius, height))
                for (const auto& [npc, at] : g_zoneMovedAt) {
                    (void)at;
                    const uintptr_t o = (ENTITY::DOES_EXIST(npc) && !IsDead(npc)) ? static_cast<uintptr_t>(DcManager::LookupObject(npc)) : 0;
                    if (o && Rd<int32_t>(o + kNpcZone + 0x88) == 4 && Rd<uint64_t>(o + kNpcZone + 0x80) != hostName)
                        DC::Call<"npc-set-zone-center-object-and-radius-and-height">(npc, SID("player"), radius, height);
                }
            g_zoneMovedAt.clear();
        }
        float g_aggroAcc = 0.0f;
        struct FoeRx { float until; bool applied; };       // client: enemies the host handed us to go for our real companion
        std::unordered_map<StringId64, FoeRx> g_foeRx;
        std::unordered_map<StringId64, float> g_foeAskAt;  // client: last kCoopFoeGiveBack per enemy

        void ReleaseAggro(StringId64 npc)
        {
            DC::Call<"npc-force-target">(npc, 0ull);
            DC::Call<"npc-prefer-target">(npc, 0ull);
        }

        void DelegateToClient(StringId64 npc)
        {
            if (!npc || g_clientOwnedHost.count(npc) != 0) return;
            g_clientOwnedHost.insert(npc);
            StatusRoleChanged(npc);
            g_enemyIdsStale = true;
            DropCombatPoseCaches(npc);                     // stop streaming host pose -> client streams back
            ReleaseAggro(npc);                             // no npc-force-target needed once client runs real AI
            if (ENTITY::DOES_EXIST(npc) && !IsDead(npc)) TakeOver(npc, true);   // perceive (host's detection meter)
            Follower& f = g_followers[npc];
            f.aiOff = true;
            f.snapped = true;
            f.haveTarget = false;
            f.lastSeen = g_clock;
            f.hostArmed = WeaponInHand(npc);               // as it is, until the client says how it is there
        }

        // the partner's live copy here (0 = none)
        StringId64 LivePartnerCopy()
        {
            for (NetPlayer& p : NetPlayers::Remotes())
                if (p.IsActiveRemote() && p.spawned && p.npcSid && ENTITY::DOES_EXIST(p.npcSid) && !IsDead(p.npcSid)) return p.npcSid;
            return 0;
        }

        constexpr float kIgnoreSec = 1.5f;   // the rise after a revive takes 1.46 s and he can do nothing in it
        // whom an enemy that runs here again wakes aware of. While his copy is ignored: our player (0), the only one left to fight.
        StringId64 WakePartner(uint64_t& wake)
        {
            if (g_clock >= g_copyIgnoredTill) return LivePartnerCopy();
            wake = coop::aggro::kAwareCertain;
            return 0;
        }

        // the teleport of a take also resets every animation (exe+1D7C030): not on an enemy our player holds or fights right here
        // (v1: 2 of 2 grabs ended 17 ms after a take).
        // shortcut: let go alive right after, its AI may start from its old place (6-13 m); teleport it at the release if that ever shows.
        bool TeleportOnTake(StringId64 npc, bool distant)
        {
            return distant || !coop::PairedWithPlayer(DC::Call<"npc-in-melee-with-player?">(npc),   // that one ends in the middle of a takedown
                DC::Call<"characters-in-melee?">(npc, SID("player"), 0ull));
        }

        // ---- an enemy that changes sides while it runs, runs on ----
        // A streamed copy has no velocity of its own: its AI began from standing. Now the hand-over gives it the streamed velocity (npc+0x1DA0)
        // and the engine's own "go on in this direction" (exe+1D54A20), and its AI a frame later: script mode has to last until the engine has
        // read that command and begun its movement from the velocity (exe+1F7C610). Whatever its AI wants then replaces it.
        struct RunOn {
            StringId64  npc = 0;
            uint32_t    pid = 0, stance = 0;
            uint64_t    wake = 0;                          // ReleaseTakeOver's
            bool        fresh = false;                     // the client takes it before this frame's Tick, the host in it
            const char* why = nullptr;                     // why it doesn't run on, nullptr = it does. Measured either way
            bool        released = false;
            float       at = 0.0f, speed = 0.0f, soon = -1.0f, slowest = 1.0e9f, own = -1.0f;
            StringId64  foe = 0;                           // FightHere: whom it hunts from its first frame on
            bool        force = false;
        };
        std::vector<RunOn> g_runOn;

        bool RunOnReady()
        {
            static int s_ok = -1;
            if (s_ok < 0) {
                static const uint8_t kGo[] = { 0x48, 0x89, 0x5C, 0x24, 0x08, 0x48, 0x89, 0x6C, 0x24, 0x10, 0x48, 0x89, 0x74, 0x24, 0x18, 0x57, 0x48, 0x83, 0xEC, 0x40 };
                static const uint8_t kStop[] = { 0x48, 0x8B, 0xC4, 0x48, 0x89, 0x58, 0x10, 0x48, 0x89, 0x70, 0x18, 0x48, 0x89, 0x78, 0x20, 0x55 };
                uint8_t go[sizeof kGo] = {}, stop[sizeof kStop] = {};
                s_ok = SafeRW(g_base + 0x1D54A20, go, sizeof go, false) && std::memcmp(go, kGo, sizeof go) == 0
                    && SafeRW(g_base + 0x1D58490, stop, sizeof stop, false) && std::memcmp(stop, kStop, sizeof stop) == 0;
                if (!s_ok) TO1_LOG("[run-on] exe+1D54A20 / 1D58490 not as expected -> an enemy that changes sides starts from standing\n");
            }
            return s_ok == 1;
        }
        // the engine keeps the two texts of both calls: literals only
        __declspec(noinline) bool GoOn(uintptr_t npc, const float* dir, const void* params)
        {
            const auto go = reinterpret_cast<void(__fastcall*)(uintptr_t, const float*, const void*, const char*, uint32_t, const char*)>(g_base + 0x1D54A20);
            __try { go(npc, dir, params, "pnr", 0, "run on"); return true; }
            __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
        }
        __declspec(noinline) void StopMoving(uintptr_t npc)
        {
            const auto stop = reinterpret_cast<void(__fastcall*)(uintptr_t, float, const char*, uint32_t, const char*)>(g_base + 0x1D58490);
            __try { stop(npc, -1.0f, "pnr", 0, "run on"); }
            __except (EXCEPTION_EXECUTE_HANDLER) {}
        }

        // true: it runs on and TickRunOn gives it its AI, false: the caller does (ReleaseTakeOver). no = the caller's own reason against it
        bool RunOnStart(StringId64 npc, const Follower& f, float yaw, uint64_t wake, const char* no)
        {
            if (f.runAt != g_clock || !(f.runSpeed >= 2.0f)) return false;   // its stream wasn't played in the last frame, or it doesn't run
            const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(npc));
            if (!o || !IsOfClass(o, kRvaNpcClassId)) return false;
            RunOn r{ npc, EnemyProcessId(o), Rd<uint32_t>(o + 0x1DD4), wake, !net::session::IsHost() };
            r.at = g_clock;
            r.speed = f.runSpeed;
            float vx = 0.0f, vz = 0.0f;
            r.why = no ? no : coop::RunOnVelocity(f.runStep, r.speed, yaw, vx, vz);
            if (!r.why) {
                if (r.stance == 0) {   // it never hunted on this PC: a calm infected has no run, "go on" would make it walk
                    const uintptr_t info = Rd<uintptr_t>(o + 0x35D0);
                    const uint64_t calm = Rd<uint64_t>(info + 8);   // the call also overwrites the stance it goes back to when it calms down
                    DC::Call<"npc-set-demeanor">(npc, 2ull, 1ull);
                    if (info && calm) Wr<uint64_t>(info + 8, calm);
                }
                alignas(16) float v[4] = { vx, 0.0f, vz, 0.0f }, dir[4] = { vx / r.speed, 0.0f, vz / r.speed, 0.0f };
                alignas(16) uint32_t params[28] = {};      // NavigateParams, 0x64 bytes, as the engine's own caller exe+559590 fills them
                params[0x3C / 4] = r.speed < 4.2f ? 1u : 2u;   // run / sprint
                params[0x48 / 4] = 0xFFFFFFFFu;
                params[0x50 / 4] = std::bit_cast<uint32_t>(1.0f);
                params[0x54 / 4] = std::bit_cast<uint32_t>(-1.0f);
                if (!r.pid || !RunOnReady() || !SafeRW(o + 0x1DA0, v, sizeof v, true) || !GoOn(o, dir, params)) r.why = "the engine refused";
            }
            r.released = r.why != nullptr;
            std::erase_if(g_runOn, [npc](const RunOn& e) { return e.npc == npc; });
            g_runOn.push_back(r);
            return !r.why;
        }

        bool StillOnRunOn(uintptr_t nav) { return Rd<uintptr_t>(Rd<uintptr_t>(nav + 0x10) + 0x10) == g_base + 0x38071E0; }   // state MovingBlind

        // the partner is gone: nobody ticks them any more
        void StopRunOn()
        {
            for (const RunOn& r : g_runOn) {
                const uintptr_t o = !r.why && ENTITY::DOES_EXIST(r.npc) ? static_cast<uintptr_t>(DcManager::LookupObject(r.npc)) : 0;
                if (o && EnemyProcessId(o) == r.pid && !IsDead(r.npc) && (!r.released || StillOnRunOn(Rd<uintptr_t>(o + 0x1BC0)))) StopMoving(o);
            }
            g_runOn.clear();
        }

        void TickRunOn()
        {
            const bool host = net::session::IsHost();
            std::erase_if(g_runOn, [host](RunOn& r) {
                const uintptr_t o = ENTITY::DOES_EXIST(r.npc) ? static_cast<uintptr_t>(DcManager::LookupObject(r.npc)) : 0;
                const bool ours = host ? g_clientOwnedHost.count(r.npc) == 0 : g_clientOwnedLocal.count(r.npc) != 0;
                if (!o || EnemyProcessId(o) != r.pid || !ours || IsDead(r.npc) || (!r.released && !g_inert.count(r.npc))) return true;
                if (!r.released) {
                    if (r.fresh) { r.fresh = false; return false; }
                    const StringId64 partner = host ? WakePartner(r.wake) : 0;   // as in ReclaimFromClient
                    ReleaseTakeOver(r.npc, partner ? 0ull : r.wake);
                    if (partner) DC::Call<"npc-make-aware-of">(r.npc, partner, 4ull, 0ull);
                    if (r.foe && ENTITY::DOES_EXIST(r.foe)) {
                        DC::Call<"npc-make-aware-of">(r.npc, r.foe, coop::aggro::kAwareCertain, 0ull);
                        if (r.force) DC::Call<"npc-force-target">(r.npc, r.foe);
                    }
                    Wr<uint8_t>(o + 0x2AF0, static_cast<uint8_t>(Rd<uint8_t>(o + 0x2AF0) | 0x10));   // it thinks this frame
                    r.released = true;
                    r.at = g_clock;
                    return false;
                }
                float v[4] = {};
                SafeRW(o + 0x1DA0, v, sizeof v, false);
                const float speed = std::hypot(v[0], v[2]), t = g_clock - r.at;
                const uintptr_t nav = Rd<uintptr_t>(o + 0x1BC0);
                const bool blind = StillOnRunOn(nav);
                if (t >= 0.1f) r.slowest = (std::min)(r.slowest, speed);   // the first frames are its start: always near 0
                if (r.soon < 0.0f && t >= 0.1f) r.soon = speed;
                if (r.own < 0.0f && !blind) r.own = t;
                if (t < 0.4f) return false;
                // its AI asked for nothing in all that time: it may not run on for ever. Not with a command waiting, nor when it is stopping
                const bool stop = !r.why && blind && Rd<uint32_t>(nav + 0x484) != 1 && Rd<uint32_t>(nav + 0x680) == 0;
                if (stop) StopMoving(o);
                static int s_logs = 0;
                if (++s_logs <= 400)
                    TO1_LOG("[run-on] %016llX %s%s: %.1f m/s at the hand-over, %.1f after 0.1 s, slowest %.1f, its AI's own move after %.2f s, demeanor %u -> %u%s\n",
                        static_cast<unsigned long long>(r.npc), r.why ? "did not run on, " : "ran on", r.why ? r.why : "", r.speed, r.soon, r.slowest, r.own,
                        r.stance, Rd<uint32_t>(o + 0x1DD4), stop ? ", stopped by us" : "");
                return true;
            });
        }

        // runOn: its AI may start a frame later. Whom it hunts then: FightHere, not a direct call
        void ReclaimFromClient(StringId64 npc, const char* why, bool runOn = false)
        {
            if (!npc || g_clientOwnedHost.erase(npc) == 0) return;
            StatusRoleChanged(npc);
            g_enemyIdsStale = true;
            g_csNextPick = 0.0f;                           // stream it from the next frame, not up to 0.5 s later
            if (const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(npc)))
                ClearGuardedEnemy(o, EnemyProcessId(o));
            ClearMuteGrenade(static_cast<uintptr_t>(DcManager::LookupObject(npc)));   // its AI runs here again
            DropCombatPoseCaches(npc, true);
            // the client's last streamed position / facing, to place our copy there before its AI resumes here
            bool hadPos = false;
            float lastPos[3] = {}, lastYaw = 0.0f;
            Follower last;
            if (const auto fi = g_followers.find(npc); fi != g_followers.end() && fi->second.haveTarget) {
                hadPos = true;
                last = fi->second;
                memcpy(lastPos, fi->second.targetPos, sizeof lastPos);
                lastYaw = fi->second.targetYaw;
            }
            g_followers.erase(npc);
            if (g_clientOwnedHost.empty()) {
                // TickFollowers is skipped once the last delegated AI is returned.
                PublishFollowerPtrs();
                PublishGuardedEnemies();
            }
            if (ENTITY::DOES_EXIST(npc) && !IsDead(npc)) {
                if (hadPos) {   // mirror of the client's take snap (an 8.75 m pop on hand-back)
                    const Transform tc = LOCATOR::GET_TRANSFORM(npc);
                    const float cur[3] = { tc.Position.x, tc.Position.y, tc.Position.z };
                    const float err = Dist3(cur, lastPos);
                    // teleport on EVERY hand-back (near: where it stands), as the client's take: client 2 pops of
                    // 8.9 / 12.4 m right after hand-backs that were all within 2 m (no "handed back" line in the host log).
                    const bool distant = err > 2.0f;
                    const Vector3 target = distant ? Vector3{ lastPos[0], lastPos[1], lastPos[2] } : tc.Position;
                    const Quaternion rot = YawQuat(distant ? lastYaw : YawOf(tc.Rotation));
                    lastYaw = YawOf(rot);
                    if (!TeleportOnTake(npc, distant)) runOn = false;
                    else {
                        net::hooks::PuppetTeleportScope allow;
                        DC::Call<"npc-teleport-to">(npc, MEMORY::ALLOC_BOUND_FRAME(target, rot));
                    }
                    LOCATOR::SET_OBJECT_LOCATOR(npc, MEMORY::ALLOC_BOUND_FRAME(target, rot));
                    if (distant) {
                        static int s_backSnapLogs = 0;
                        if (++s_backSnapLogs <= 30 || s_backSnapLogs % 100 == 0)
                            TO1_LOG("[enemy-ai] %016llX was %.1f m from where the client had it: moved there\n", static_cast<unsigned long long>(npc), err);
                    }
                }
                ReleaseAggro(npc);
                // it was hunting the partner. Waking it with combat awareness of the HOST (level 4 on SID("player"))
                // handed it the hidden host's exact position whenever the client broke line of sight and the host was nearer
                // (aggro-swap) or the lease ran out. It keeps the partner as its last known contact instead (where the client
                // was) and has to find the host with its own senses. No partner copy (clear-all on leave / death): as before.
                if (!RunOnStart(npc, last, lastYaw, 4ull, runOn ? nullptr : "it fights here")) {
                    uint64_t wake = 4;
                    const StringId64 partner = WakePartner(wake);
                    ReleaseTakeOver(npc, partner ? 0ull : wake);
                    if (partner) DC::Call<"npc-make-aware-of">(npc, partner, 4ull, 0ull);
                }
            }
            if (++g_authLogs <= 60 || g_authLogs % 50 == 0)
                TO1_LOG("[enemy-ai] %016llX runs on the host again (%s)\n", static_cast<unsigned long long>(npc), why);
        }
        // right after ReclaimFromClient: it fights this one. While it runs on, its AI is still off: told when that starts
        void FightHere(StringId64 npc, StringId64 foe, bool force)
        {
            for (RunOn& r : g_runOn)
                if (r.npc == npc && !r.released) { r.foe = foe; r.force = force; r.fresh = true; return; }   // fresh: OnBuddyFoe comes before this frame's Tick
            DC::Call<"npc-make-aware-of">(npc, foe, coop::aggro::kAwareCertain, 0ull);
            if (force) DC::Call<"npc-force-target">(npc, foe);
        }

        void ClearAllAggro()
        {
            int released = 0;
            std::vector<StringId64> owned(g_clientOwnedHost.begin(), g_clientOwnedHost.end());
            for (StringId64 npc : owned) {
                ReclaimFromClient(npc, "the encounter is over");
                ++released;
            }
            for (const auto& [npc, st] : g_aggro)
                if ((st.target == coop::aggro::AggroTarget::Partner || st.foeForced) && npc && ENTITY::DOES_EXIST(npc) && !IsDead(npc)) {
                    ReleaseAggro(npc);
                    ++released;
                }
            if (released) TO1_LOG("[enemy-ai] all %d enemies of the client run on the host again\n", released);
            g_aggro.clear();
            g_hostHitAt.clear();
            g_hostAlert.clear();
            g_clientOwnedHost.clear();
            g_aggroSwaps = 0;
            RestoreZonesToHost();
            g_copyTrailN = g_copyTrailHead = 0;
            g_dogSniffAt.clear();
            for (const auto& [npc, rx] : g_foeRx) if (rx.applied && ENTITY::DOES_EXIST(npc) && !IsDead(npc)) DC::Call<"npc-force-target">(npc, 0ull);
            g_foeRx.clear();
            g_foeAskAt.clear();
        }

        bool AnyAggroOnPartner()
        {
            for (const auto& [npc, st] : g_aggro) if (st.target == coop::aggro::AggroTarget::Partner) return true;
            return false;
        }

        float DistTo(const Transform& a, const Transform& b)
        {
            const float dx = a.Position.x - b.Position.x, dy = a.Position.y - b.Position.y, dz = a.Position.z - b.Position.z;
            return std::sqrt(dx * dx + dy * dy + dz * dz);
        }


        // a host-run enemy hunts the partner's copy, re-applied every 2 s; ReleaseAggro undoes it on swap / delegate
        void HuntCopy(StringId64 npc, StringId64 partnerSid, AggroState& st)
        {
            // just taken back: its AI may still be off (RunOn), and the engine drops "certain" when "lost" was told in the same frame. At the next look
            if (g_clock - st.lastSwapAt < 0.1f || (st.target == coop::aggro::AggroTarget::Partner && g_clock - st.capForcedAt < 2.0f)) return;
            st.capForcedAt = g_clock;
            DC::Call<"npc-make-aware-of">(npc, partnerSid, coop::aggro::kAwareCertain, 0ull);   // was 4 = "lost"
            DC::Call<"npc-force-target">(npc, partnerSid);
            static int s_logs = 0;
            if (++s_logs <= 400) TO1_LOG("[enemy-ai] %016llX stays on the host and hunts the client (%d run there already)\n", static_cast<unsigned long long>(npc), static_cast<int>(g_clientOwnedHost.size()));
        }

        // host, No Return encounter, 2 Hz
        // all kStreams - 1 delegation slots are taken and one more enemy should go for the partner. Above the
        // cap it stayed host-native and, as target scoring never picks a non-Player (exe+6D2220 / 6D2650), ignored the client.
        // (1) the delegated enemy farthest from the partner (more than kCapSwapMargin farther than this one) goes back to the host
        // so the nearest ones are run by the client; (2) otherwise a gun-carrying human is forced onto the copy (natives,
        // its bullets reach the partner through the health hook).
        // Return a freed slot's former owner. With no eviction, forced reports the ranged fallback.
        StringId64 CapOverflow(StringId64 npc, float dPartner, const Transform& tp, StringId64 partnerSid, AggroState& st, bool& forced)
        {
            std::vector<StringId64> owned;
            std::vector<float> dist;
            for (StringId64 o : g_clientOwnedHost) {
                if (o == g_rvNpc || o == g_rxAnimNpc || BossIgcHolds(o) || !ENTITY::DOES_EXIST(o)) continue;
                owned.push_back(o);
                dist.push_back(DistTo(LOCATOR::GET_TRANSFORM(o), tp));
            }
            const int farIdx = coop::aggro::PickCapSwap(dist.data(), static_cast<int>(dist.size()), dPartner, coop::aggro::kCapSwapMargin);
            if (farIdx >= 0) {
                AggroState& fs = g_aggro[owned[farIdx]];
                ReclaimFromClient(owned[farIdx], "too many on the partner's PC", true);
                fs.target = coop::aggro::AggroTarget::NativeHost;
                fs.lastSwapAt = g_clock;
                fs.noDelegateUntil = g_clock + kRedelegateSec;
                return owned[farIdx];
            }
            const uintptr_t obj = static_cast<uintptr_t>(DcManager::LookupObject(npc));
            if (!obj || IsDog(npc) || IsOfClass(obj, kRvaInfectedClassId)
                || DC::Call<"npc-has-melee-weapon?">(npc) != 0) return 0;
            forced = true;
            HuntCopy(npc, partnerSid, st);
            return 0;
        }

        // FoeSide inputs. A host-run enemy: a melee action pairing it with the partner's copy or our copy
        // of the partner's companion (characters-in-melee? exe+E6CC00: the action's 4 participants +0x10E8 / attacker +0x1118), its target
        // (npc-get-target exe+63B8E0 = the target's +0xC0 name) and distance; our own companion counts for our side (its grappler, or it
        // targets it from < 4 m). A client-run enemy (posed here): within 2.5 m of the partner's companion while that one is in a melee
        // (partner's flags), the mirror of g_localBuddyGrappler. Sets the hold; meleeP / buddyP = paired with / fights the partner's side.
        int CheckFoe(StringId64 npc, bool clientOwned, const Transform& te, StringId64 partnerSid, AggroState& st, bool& meleeP, bool& buddyP)
        {
            const StringId64 rb = (g_remoteBuddyCopySid && ENTITY::DOES_EXIST(g_remoteBuddyCopySid) && !IsDead(g_remoteBuddyCopySid)) ? g_remoteBuddyCopySid : 0;
            meleeP = buddyP = false;
            int foe = 0;
            if (clientOwned) {
                const float dx = te.Position.x - g_remoteBuddyPos[0], dy = te.Position.y - g_remoteBuddyPos[1], dz = te.Position.z - g_remoteBuddyPos[2];
                meleeP = buddyP = rb && g_remoteBuddyHavePos && (g_remoteBuddyFlags & coop::kBuddyFlagInMelee) != 0 && dx * dx + dy * dy + dz * dz < 2.5f * 2.5f;
                foe = meleeP ? 1 : 0;
            }
            else {
                const StringId64 lb = (g_localBuddySid && ENTITY::DOES_EXIST(g_localBuddySid) && !IsDead(g_localBuddySid)) ? g_localBuddySid : 0;
                const bool mRb = rb && DC::Call<"characters-in-melee?">(npc, rb, 0ull) == 1;
                const bool mPc = DC::Call<"characters-in-melee?">(npc, partnerSid, 0ull) == 1;
                const uint64_t tgt = DC::Call<"npc-get-target">(npc);
                const bool tRb = rb && tgt == rb, tPc = tgt == partnerSid, tLb = lb && tgt == lb;
                const float dP = tRb ? DistTo(te, LOCATOR::GET_TRANSFORM(rb)) : (tPc ? DistTo(te, LOCATOR::GET_TRANSFORM(partnerSid)) : 1.0e9f);
                const float dH = tLb ? DistTo(te, LOCATOR::GET_TRANSFORM(lb)) : 1.0e9f;
                // our player within kFoeNearDist too = it stands between both players: no target-only hand-off (18:17:10 runners
                // 58E649/58E648.. went host -> client and back within 0.15 s: each PC's AI had the other player's copy as its target)
                const bool hNear = DistTo(te, LOCATOR::GET_TRANSFORM(SID("player"))) < coop::aggro::kFoeNearDist;
                foe = coop::aggro::FoeSide(npc == g_localBuddyGrappler, mRb || mPc, tLb, dH, (tRb || tPc) && !hNear, dP);
                meleeP = mRb || mPc;
                buddyP = mRb || (tRb && !mPc);
            }
            if (foe) { st.foeSide = static_cast<int8_t>(foe); st.foeUntil = g_clock + coop::aggro::kFoeHoldSec; }
            if (foe > 0) st.foeBuddy = buddyP;
            return foe;
        }

        // a host-run enemy that fights the partner's side here is delegated now. A melee / grab it holds on a posed copy is
        // aborted first (the copy cannot play its half; npc-abort-melee-action exe+E683F0 -> exe+E661B0); for the partner's companion the
        // client is told to point it at its real one (kCoopFoeTakeIt). The partner player needs nothing: delegation wakes it aware of him.
        void HandFoeToClient(StringId64 npc, bool melee, bool buddy)
        {
            if (melee) DC::Call<"npc-abort-melee-action">(npc);
            if (buddy) {
                CoopBuddyFoeEvent e{};
                e.encEpoch = g_encEpoch;
                e.npc = npc;
                e.kind = kCoopFoeTakeIt;
                e.who = kCoopFoeCompanion;
                net::session::SendEvent(NEVT_COOP_BUDDY_FOE, e);
            }
            static int s_logs = 0;
            if (++s_logs <= 400) TO1_LOG("[enemy-ai] %016llX goes to the client: it fights the client's %s\n", static_cast<unsigned long long>(npc), buddy ? "companion" : "player");
        }

        // (client, 10 Hz). (a) kCoopFoeTakeIt: the host delegated an enemy that fought our companion's copy there; once its AI runs
        // here (OnHostState took it) it is pointed at our REAL companion (npc-make-aware-of 4 + npc-force-target exe+6388A0), released when
        // the hold ends. (b) An enemy whose AI runs here and fights the HOST's side here (paired with the host's copy or our copy of the
        // host's companion, or targets one from < 4 m): a paired melee on the posed copy is aborted and the host takes it back (kCoopFoeGiveBack).
        float g_foeAcc = 0.0f;
        void TickFoeClient(float dt)
        {
            g_foeAcc += dt;
            if (g_foeAcc < 0.1f) return;
            g_foeAcc = 0.0f;
            const StringId64 lb = (g_localBuddySid && ENTITY::DOES_EXIST(g_localBuddySid) && !IsDead(g_localBuddySid)) ? g_localBuddySid : 0;
            for (auto it = g_foeRx.begin(); it != g_foeRx.end();) {
                const StringId64 npc = it->first;
                FoeRx& r = it->second;
                const bool live = ENTITY::DOES_EXIST(npc) && !IsDeadOrZeroHp(npc), owned = g_clientOwnedLocal.count(npc) != 0;
                if (!live || g_clock >= r.until || (r.applied && !owned)) {   // over, or the host took it back meanwhile
                    if (r.applied && live) DC::Call<"npc-force-target">(npc, 0ull);
                    it = g_foeRx.erase(it);
                    continue;
                }
                if (!r.applied && owned && lb && !g_inert.count(npc)) {   // its AI may start a frame after the take (RunOn)
                    DC::Call<"npc-make-aware-of">(npc, lb, coop::aggro::kAwareCertain, 0ull);   // was 4 = "lost"
                    DC::Call<"npc-force-target">(npc, lb);
                    r.applied = true;
                    TO1_LOG("[enemy-ai] %016llX runs on this PC and goes for our companion\n", static_cast<unsigned long long>(npc));
                }
                ++it;
            }
            const StringId64 rb = (g_remoteBuddyCopySid && ENTITY::DOES_EXIST(g_remoteBuddyCopySid) && !IsDead(g_remoteBuddyCopySid)) ? g_remoteBuddyCopySid : 0;
            const StringId64 hc = LivePartnerCopy();       // the host's copy here
            if (g_clientOwnedLocal.empty() || (!rb && !hc)) return;
            static int s_logs = 0;
            for (StringId64 npc : g_clientOwnedLocal) {
                if (!ENTITY::DOES_EXIST(npc) || IsDeadOrZeroHp(npc) || g_foeRx.count(npc) != 0 || (g_pulled.him && npc == g_pulled.npc)) continue;   // the game's own rescue pairs it with his copy
                const bool mRb = rb && DC::Call<"characters-in-melee?">(npc, rb, 0ull) == 1;
                const bool mHc = hc && DC::Call<"characters-in-melee?">(npc, hc, 0ull) == 1;
                const auto follower = g_followers.find(npc);
                if (follower != g_followers.end() && coop::FoeTakeSettling(g_clock, follower->second.clientTakeAt, mRb || mHc)) continue;
                const uint64_t tgt = DC::Call<"npc-get-target">(npc);
                const bool tRb = rb && tgt == rb, tHc = hc && tgt == hc, tLb = lb && tgt == lb;
                const Transform te = LOCATOR::GET_TRANSFORM(npc);
                const float dH = tRb ? DistTo(te, LOCATOR::GET_TRANSFORM(rb)) : (tHc ? DistTo(te, LOCATOR::GET_TRANSFORM(hc)) : 1.0e9f);
                const float dP = tLb ? DistTo(te, LOCATOR::GET_TRANSFORM(lb)) : 1.0e9f;
                const bool mOurs = npc == g_localBuddyGrappler || DC::Call<"npc-in-melee-with-player?">(npc) == 1;
                const bool pNear = DistTo(te, LOCATOR::GET_TRANSFORM(SID("player"))) < coop::aggro::kFoeNearDist;   // between both players: no give-back
                if (coop::aggro::FoeSide(mRb || mHc, mOurs, tRb || tHc, dH, tLb || pNear, pNear ? 0.0f : dP) >= 0) continue;
                float& at = g_foeAskAt[npc];
                if (at > 0.0f && g_clock - at < 1.5f) continue;
                if (!mRb && !mHc && ReactingFullBody(npc)) continue;   // the take would end its stun / stagger (coop::ReactHold)
                at = g_clock > 0.0f ? g_clock : 0.001f;
                if (mRb || mHc) DC::Call<"npc-abort-melee-action">(npc);
                if (g_clock < g_copyIgnoredTill) continue;             // the host is down: it stays with us
                CoopBuddyFoeEvent e{};
                e.encEpoch = g_encEpoch;
                e.npc = npc;
                e.kind = kCoopFoeGiveBack;
                e.who = (mRb || (tRb && !mHc)) ? kCoopFoeCompanion : kCoopFoePlayer;
                net::session::SendEvent(NEVT_COOP_BUDDY_FOE, e);
                if (++s_logs <= 400) TO1_LOG("[enemy-ai] %016llX fights the host's %s: the host was asked to run it\n", static_cast<unsigned long long>(npc), e.who == kCoopFoeCompanion ? "companion" : "player");
            }
        }

        // host-run infected follow the nearer player's zone (see kZoner), or that of the only one who stands
        void TickInfectedZones(StringId64 partnerSid, const Transform& th, const Transform& tp, int side)
        {
            for (auto it = g_zoneMovedAt.begin(); it != g_zoneMovedAt.end();)
                if (!ENTITY::DOES_EXIST(it->first) || IsDead(it->first)) it = g_zoneMovedAt.erase(it); else ++it;
            float radius = 0.0f, height = 0.0f;
            if (!ZoneParams(radius, height)) return;
            const uintptr_t hp = static_cast<uintptr_t>(DcManager::LookupObject(SID("player")));
            const uint64_t hostName = hp ? Rd<uint64_t>(hp + 0xC0) : 0;
            if (!hostName) return;
            for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                if (!npc || IsPuppet(npc) || g_clientOwnedHost.count(npc) != 0 || !ENTITY::DOES_EXIST(npc) || IsDead(npc)) continue;
                const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(npc));
                if (!o || Rd<int32_t>(o + kNpcZone + 0x88) != 4 || !(Rd<float>(o + kNpcZone + 0x70) < 1.0e30f)) continue;
                const uint64_t centre = Rd<uint64_t>(o + kNpcZone + 0x80);
                const bool onPartner = centre == partnerSid;
                if (!onPartner && centre != hostName) continue;   // not the zoner's zone
                const auto mv = g_zoneMovedAt.find(npc);
                if (!side && mv != g_zoneMovedAt.end() && g_clock - mv->second < coop::aggro::kZoneHoldSec) continue;
                const uint64_t tgt = DC::Call<"npc-get-target">(npc);
                const int64_t aH = static_cast<int64_t>(DC::Call<"npc-get-awareness">(npc, SID("player")));   // missing native = -1
                const int64_t aP = static_cast<int64_t>(DC::Call<"npc-get-awareness">(npc, partnerSid));
                const Transform te = LOCATOR::GET_TRANSFORM(npc);
                const float dH = DistTo(te, th), dP = DistTo(te, tp);
                const bool want = coop::aggro::ZoneOnPartner(onPartner, dH, dP, aH > 0 || tgt == hostName, aP > 0 || tgt == partnerSid, side);
                if (want == onPartner) continue;
                DC::Call<"npc-set-zone-center-object-and-radius-and-height">(npc, want ? partnerSid : SID("player"), radius, height);
                g_zoneMovedAt[npc] = g_clock;
            }
        }

        // an idle host-run dog (no target, unaware of both, not on our player's trail -- TickAggroSplit's stealth filter)
        // near the partner's copy or its trail notices the copy (awareness 1). It is a split candidate then: handed to the client it wakes at
        // level 1 there (HostAlertLevel) and follows the client's real scent trail; kept here it goes to check the copy.
        bool DogSniffPartner(StringId64 npc, StringId64 partnerSid, const Transform& tp)
        {
            if (Rd<uint8_t>(static_cast<uintptr_t>(DcManager::LookupObject(partnerSid)) + 0x178) & 8) return false;   // unsmellable (invisible while prone)
            const auto it = g_dogSniffAt.find(npc);
            if (it != g_dogSniffAt.end() && g_clock - it->second < 6.0f) return false;
            const Transform td = LOCATOR::GET_TRANSFORM(npc);
            const float dog[3] = { td.Position.x, td.Position.y, td.Position.z }, copy[3] = { tp.Position.x, tp.Position.y, tp.Position.z };
            if (!coop::aggro::DogSmellsPartner(g_copyTrail, g_copyTrailN, dog, copy)) return false;
            g_dogSniffAt[npc] = g_clock;
            DC::Call<"npc-make-aware-of">(npc, partnerSid, 1ull, 0ull);
            return true;
        }

        void TickAggroSplit(float dt, EnemyRoster& roster)
        {
            using coop::aggro::AggroTarget;
            const int side = coop::aggro::StandingSide(g_clock < g_weIgnoredTill, g_clock < g_copyIgnoredTill);
            static int s_side = 0;
            const bool turned = std::exchange(s_side, side) != side;
            g_aggroAcc += dt;
            if (g_aggroAcc < 0.5f && !g_meleeOnTheirs && !turned) return;
            g_aggroAcc = 0.0f;
            if (!net::session::IsHost() || !net::session::IsConnected() || !coop::InNoReturn() || coop::InNoReturnHub()) {
                if (!g_aggro.empty()) ClearAllAggro();
                else if (!g_zoneMovedAt.empty()) RestoreZonesToHost();
                return;
            }
            const StringId64 hostSid = SID("player");
            StringId64 partnerSid = 0;
            bool silent = false;                                   // a dead line: nothing is handed over, the session may end before the lease does
            for (NetPlayer& p : NetPlayers::Remotes())
                if (p.IsActiveRemote() && p.spawned && p.npcSid && ENTITY::DOES_EXIST(p.npcSid) && !IsDead(p.npcSid)) {
                    partnerSid = p.npcSid;
                    silent = p.hasState && net::session::Now() - p.lastPacketTime > 1.0f;
                    break;
                }
            if (!partnerSid || !ENTITY::DOES_EXIST(hostSid)) {
                if (AnyAggroOnPartner()) ClearAllAggro();
                else if (!g_zoneMovedAt.empty()) RestoreZonesToHost();
                return;
            }
            const Transform tpNow = LOCATOR::GET_TRANSFORM(partnerSid);   // the copy's trail for the dogs
            {
                float* tr = g_copyTrail + 3 * g_copyTrailHead;
                tr[0] = tpNow.Position.x; tr[1] = tpNow.Position.y; tr[2] = tpNow.Position.z;
                g_copyTrailHead = (g_copyTrailHead + 1) % kCopyTrailN;
                if (g_copyTrailN < kCopyTrailN) ++g_copyTrailN;
            }
            // Remove worker guards before a dead delegate becomes a ragdoll.
            const size_t ownedBeforePrune = g_clientOwnedHost.size();
            auto dropDeadFollower = [](StringId64 npc) {
                if (const auto o = static_cast<uintptr_t>(DcManager::LookupObject(npc))) ClearGuardedEnemy(o, EnemyProcessId(o));
                DropCombatPoseCaches(npc);
                g_followers.erase(npc);
            };
            for (auto it = g_aggro.begin(); it != g_aggro.end();) {
                if (!ENTITY::DOES_EXIST(it->first) || IsDead(it->first)) {
                    g_clientOwnedHost.erase(it->first);
                    dropDeadFollower(it->first);
                    it = g_aggro.erase(it);
                } else ++it;
            }
            for (auto it = g_clientOwnedHost.begin(); it != g_clientOwnedHost.end();) {
                if (!ENTITY::DOES_EXIST(*it) || IsDead(*it)) { dropDeadFollower(*it); it = g_clientOwnedHost.erase(it); }
                else ++it;
            }
            if (g_clientOwnedHost.size() != ownedBeforePrune) {
                g_enemyIdsStale = true;
                PublishFollowerPtrs();
                PublishGuardedEnemies();
            }
            {   // H4: delegation lease. No client pose for kClientLeaseSec (the client lacks it, its 8 stream channels or ours
                // are full, it stalled) = a frozen enemy here that never attacks and never dies: take it back.
                std::vector<StringId64> stale;
                for (StringId64 npc : g_clientOwnedHost) {
                    if (coop::DelegationHeld(npc == g_rvNpc, npc == g_rxAnimNpc, g_rvDeadAt.count(npc) != 0) || BossIgcHolds(npc)) continue;   // posed by the partner's execution / melee stream (or our boss cinematic)
                    const auto f = g_followers.find(npc);
                    if (f == g_followers.end() || g_clock - f->second.lastSeen > (f->second.haveTarget ? kClientLeaseSec : kFirstPoseSec)) stale.push_back(npc);
                }
                for (StringId64 npc : stale) {
                    AggroState& expired = g_aggro[npc];
                    expired.noDelegateUntil = g_clock + kRedelegateSec;
                    expired.target = AggroTarget::NativeHost;
                    expired.lastSwapAt = g_clock;
                    ReclaimFromClient(npc, "nothing came from the partner for it");
                }
            }
            // rebuilt below from this pass's candidates. a client-run enemy keeps the level it was handed over with: a client that
            // takes it late (its copy spawned later) woke it with the 4 = "lost" this pass assumes for client-run ones (10 of 92 hand-offs)
            std::erase_if(g_hostAlert, [](const auto& e) { return g_clientOwnedHost.count(e.first) == 0; });

            struct Cand { StringId64 npc; int64_t hostAware; };
            std::vector<Cand> cands;
            std::unordered_set<StringId64> seenCand;
            int hostCount = 0, partnerCount = 0;
            auto considerCand = [&](StringId64 npc) {
                if (!npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDead(npc) || !seenCand.insert(npc).second) return;
                if (npc == g_vpNpc || (npc == g_txAnimNpc && g_clientOwnedHost.count(npc) == 0) || BossIgcHolds(npc)) return;   // mid-execution / melee stream (no authority swap mid-cinematic)
                // ... but OUR melee on a client-run enemy is the reason to take it back (18:32:50: the host punched client-run
                // 6758FBA7.. 100 -> 60; the reclaim waited until 2 s after the last hit, 53.063, its copy here posed by the client's AI meanwhile)
                const bool clientOwned = g_clientOwnedHost.count(npc) != 0;
                uint64_t curTarget = clientOwned ? 0 : DC::Call<"npc-get-target">(npc);
                if (curTarget == ~0ull) curTarget = 0;
                const int64_t hostAware = clientOwned ? 4 : static_cast<int64_t>(DC::Call<"npc-get-awareness">(npc, hostSid));
                const auto st = g_aggro.find(npc);
                const float lastHit = st != g_aggro.end() ? st->second.lastPartnerHitAt : -100.0f;
                // stealth: an enemy that has no target, does not know the host and was not hurt by the partner is left alone
                // ... unless it noticed the partner copy. Target scoring skips non-Player targets (S3:
                // exe+6D2220/6D2650), so curTarget stays 0 and such an enemy never reached DelegateToClient (the client AI sees the client).
                // ... or a dog on a scent trail. Scent trails exist only for real players (manager exe+3DDCDF0, one slot per
                // player, FindTrail exe+706390 by the character's +0xC0 id): the client's copy has none, so a host dog sniffing the
                // host's trail is offered to the distance split; delegated, its real AI on the client follows the client's own trail.
                if (!clientOwned && curTarget == 0 && hostAware <= 0 && !coop::aggro::PartnerHitIsRecent(g_clock, lastHit)
                    && static_cast<int64_t>(DC::Call<"npc-get-awareness">(npc, partnerSid)) <= 0   // missing native = -1
                    && !(IsDog(npc) && DC::Call<"npc-has-scent?">(npc) == 1)
                    && !(IsDog(npc) && side >= 0 && DogSniffPartner(npc, partnerSid, tpNow))) return;
                cands.push_back({ npc, hostAware });
                if (st != g_aggro.end() && st->second.target == AggroTarget::Partner) ++partnerCount; else ++hostCount;
            };
            for (StringId64 npc : roster.Get(FEDRA::GET_ALL_ENEMIES)) considerCand(npc);
            for (StringId64 npc : g_clientOwnedHost) considerCand(npc);
            if (turned) TO1_LOG("[down-ai] %s (%d enemies know of us)\n", side > 0 ? "we are down: every enemy goes for the partner" : side < 0 ? "the partner is down: every enemy goes for us"
                : "nobody or both down: the enemies choose between us again", static_cast<int>(cands.size()));
            const bool wmHold = !cands.empty() && ENTITY::DOES_EXIST(kWmMgr) && floatFromUint64(DC::Call<"get-float">(kWmTimer, kWmMgr)) > 0.0f;
            if (!cands.empty()) {
                const Transform th = LOCATOR::GET_TRANSFORM(hostSid);
                const Transform tp = LOCATOR::GET_TRANSFORM(partnerSid);
                for (const Cand& c : cands) {
                    AggroState& st = g_aggro[c.npc];
                    const bool wasClientOwned = g_clientOwnedHost.count(c.npc) != 0;
                    const Transform te = LOCATOR::GET_TRANSFORM(c.npc);
                    coop::aggro::AggroInput in;
                    in.dHost = DistTo(te, th);
                    in.dPartner = DistTo(te, tp);
                    in.partnerAlive = true;
                    in.partnerHitRecent = coop::aggro::PartnerHitIsRecent(g_clock, st.lastPartnerHitAt);
                    const auto hh = g_hostHitAt.find(c.npc);   // a client-run enemy never targets the host's copy: a host hit takes it back
                    in.hostHitRecent = hh != g_hostHitAt.end() && coop::aggro::PartnerHitIsRecent(g_clock, hh->second);
                    // we went down in a fight with an enemy of the partner's PC: that no longer brings it here
                    const bool hostPaired = !(side > 0 && wasClientOwned) && coop::PairedWithPlayer(DC::Call<"npc-in-melee-with-player?">(c.npc),
                        DC::Call<"characters-in-melee?">(c.npc, hostSid, 0ull));
                    in.inMeleeWithHost = !wasClientOwned && hostPaired;
                    in.cur = st.target;
                    in.sinceLastSwapSec = g_clock - st.lastSwapAt;
                    in.sinceQuickSwapSec = g_clock - st.quickSwapAt;
                    in.hostCount = hostCount;
                    in.partnerCount = partnerCount;
                    in.side = side;
                    int64_t pAware = wasClientOwned ? 4 : static_cast<int64_t>(DC::Call<"npc-get-awareness">(c.npc, partnerSid));   // read before the decision
                    if (pAware == static_cast<int64_t>(~0ull)) pAware = 0;
                    if (const int64_t mirror = wmHold && !wasClientOwned ? coop::aggro::MirrorAware(c.hostAware, pAware) : 0) {   // the wave's awareness, both players
                        pAware = mirror;
                        DC::Call<"npc-make-aware-of">(c.npc, partnerSid, static_cast<uint64_t>(pAware), 0ull);
                    }
                    in.partnerAware = pAware > 0;
                    // Never yank an enemy back while the client is streaming a grab/execution (g_rvNpc)
                    // or while it is actively grappling our host AI companion (g_localBuddyGrappler)
                    bool foeMelee = false, foeBuddy = false;   // it fights the other side's character here -> that side runs it
                    if (!in.inMeleeWithHost) CheckFoe(c.npc, wasClientOwned, te, partnerSid, st, foeMelee, foeBuddy);
                    const bool foeHeld = g_clock < st.foeUntil && coop::aggro::FoeHoldCounts(st.foeSide, side);
                    const char* why = foeHeld ? "foe" : "";
                    const AggroTarget other = foeHeld ? (st.foeSide > 0 ? AggroTarget::Partner : AggroTarget::NativeHost) : coop::aggro::DecideAggroTarget(in, &why);
                    // the partner is down: one that grapples his companion over there ends that first
                    const AggroTarget wanted = coop::aggro::PairedTarget(c.npc == g_rvNpc || (side < 0 && wasClientOwned && foeMelee), hostPaired, c.npc == g_localBuddyGrappler, other);
                    if (side < 0 && !wasClientOwned) {
                        if (foeMelee) DC::Call<"npc-abort-melee-action">(c.npc);   // on a copy, and it can't be handed over now
                        if (coop::aggro::AwareOfStanding(pAware, c.hostAware) != c.hostAware) DC::Call<"npc-make-aware-of">(c.npc, hostSid, coop::aggro::kAwareCertain, 0ull);
                    }
                    if (side > 0) pAware = coop::aggro::AwareOfStanding(c.hostAware, pAware);   // it wakes over there with that
                    if (c.npc == g_rvNpc) why = "execution";
                    else if (hostPaired) why = "host melee";
                    else if (c.npc == g_localBuddyGrappler) why = "buddy grapple";
                    bool forced = false;
                    const auto kn = g_known.find(c.npc);   // just spawned: the guest may not have it yet
                    const bool guestLacks = coop::aggro::GuestMayLackIt(kn == g_known.end() ? 0.0f : g_clock - kn->second.seenAt);
                    // it changes sides after its hit reaction (coop::ReactHold); melee and grabs still at once
                    const bool reacting = ReactingFullBody(c.npc) || (wasClientOwned && RxStatus(c.npc, coop::kCoopStatusStunned | coop::kCoopStatusReacting));
                    const bool hold = st.react.Held(reacting, g_clock) && !hostPaired && !foeMelee && c.npc != g_rvNpc && c.npc != g_localBuddyGrappler;
                    if (hold && (wanted == AggroTarget::Partner) != wasClientOwned && st.holdLogged != st.react.since) {
                        st.holdLogged = st.react.since;
                        static int s_holdLogs = 0;
                        if (++s_holdLogs <= 200) TO1_LOG("[enemy-ai] %016llX: hit reaction plays, it changes sides after it\n", static_cast<unsigned long long>(c.npc));
                    }
                    if (!hold && wanted == AggroTarget::Partner && !wasClientOwned && g_clock >= st.noDelegateUntil && !guestLacks && !silent) {
                        if (g_clientOwnedHost.size() >= static_cast<size_t>(kStreams - 1)) {
                            const StringId64 evicted = CapOverflow(c.npc, in.dPartner, tp, partnerSid, st, forced);
                            if (evicted && std::any_of(cands.begin(), cands.end(), [evicted](const Cand& other) { return other.npc == evicted; }))
                                coop::aggro::CountTransfer(AggroTarget::Partner, AggroTarget::NativeHost, hostCount, partnerCount);
                        }
                        if (g_clientOwnedHost.size() < static_cast<size_t>(kStreams - 1)) {
                            // Both a free slot and an eviction need identical paired action cleanup and buddy routing.
                            if (foeHeld && st.foeSide > 0) HandFoeToClient(c.npc, foeMelee, st.foeBuddy);
                            DelegateToClient(c.npc);
                        }
                    }
                    // we are down and it can't go over now (no slot, just spawned, no news of it or nothing at all from there): in the fight it hunts the copy
                    if (side > 0 && !hold && !forced && wanted == AggroTarget::Partner && pAware >= 2 && g_clientOwnedHost.count(c.npc) == 0) {
                        forced = true;
                        HuntCopy(c.npc, partnerSid, st);
                    }
                    const AggroTarget next = hold ? st.target : coop::aggro::EffectiveTarget(wanted, g_clientOwnedHost.count(c.npc) != 0, forced);
                    const bool change = next != st.target;
                    coop::aggro::CountTransfer(st.target, next, hostCount, partnerCount);
                    if (next == AggroTarget::Partner) {
                        st.lastApplyAt = g_clock;
                    }
                    else if (wasClientOwned || change) {       // Partner -> NativeHost
                        ReclaimFromClient(c.npc, in.hostHitRecent ? "we hit it" : *why ? why : "it turned to us", !hostPaired);
                        ReleaseAggro(c.npc);
                        if (wasClientOwned && in.hostHitRecent) FightHere(c.npc, hostSid, false);   // it knows who shot it (was 4 = "lost")
                        if (wasClientOwned && hostPaired && !in.hostHitRecent) DC::Call<"npc-make-aware-of">(c.npc, hostSid, coop::aggro::kAwareCertain, 0ull);
                        // no hand-off back for a cooldown: ReclaimFromClient wakes it aware of the partner's copy only, CheckFoe
                        // then saw it target that copy and delegated it again (18:32:53.063 reclaimed "the host hit it" -> 53.570 [foe] host -> client)
                        if (wasClientOwned) st.noDelegateUntil = (std::max)(st.noDelegateUntil, g_clock + coop::aggro::kAggroCooldownSec);
                        if (wasClientOwned && hostPaired) {
                            static int s_pairLogs = 0;
                            if (++s_pairLogs <= 400) TO1_LOG("[enemy-ai] %016llX: our player fights it hand to hand\n", static_cast<unsigned long long>(c.npc));
                        }
                        st.lastApplyAt = g_clock;
                    }
                    if (change) {
                        if (next == AggroTarget::Partner && g_aggroSwaps < 60)   // the way back is logged by ReclaimFromClient
                            TO1_LOG("[enemy-ai] %016llX goes to the client (%.1f m to host, %.1f m to client%s%s%s%s)\n",
                                static_cast<unsigned long long>(c.npc), in.dHost, in.dPartner, in.hostHitRecent ? ", hit by host" : "", in.partnerHitRecent ? ", hit by client" : "", *why ? ", " : "", why);
                        st.target = next;
                        if (in.sinceLastSwapSec < coop::aggro::kAggroSettleSec) st.quickSwapAt = g_clock;
                        st.lastSwapAt = g_clock;
                        ++g_aggroSwaps;
                    }
                    if (st.foeForced && !foeHeld) {            // the fight with our companion is over: its own targeting again
                        if (!forced && g_clientOwnedHost.count(c.npc) == 0) DC::Call<"npc-force-target">(c.npc, 0ull);
                        st.foeForced = false;
                    }
                    if (const uint8_t lvl = coop::HostAlertLevel(pAware, next == AggroTarget::Partner); lvl && !wasClientOwned) g_hostAlert[c.npc] = lvl;
                }
            }
            TickInfectedZones(partnerSid, LOCATOR::GET_TRANSFORM(hostSid), tpNow, side);
        }
    }

    // a boss cinematic animates both players
    bool BossIgcActive()
    {
        for (int i = 0; i < kBossIgcN; ++i)
            if (g_bossIgc[i].state && (g_bossIgc[i].state == kBossIgc[i].start || InPair(g_bossIgc[i].state, kBossIgc[i].play))) return true;
        return false;
    }

    // The timed "ignored by NPCs" that set-focusable-ignore/f writes (exe+1B10C60): char +0x380 = its clock ([+0xD0] + 0x10, 300 << 32 a second). Ignored
    // while that is under 1/30 s old (exe+1B05BF0, signed). Written kIgnoreSec ahead every frame of the down, so it outlasts a slow frame, is the short
    // protection while he gets up, and ends by itself whatever happens to the down. Never the game's own bit (+0x379).
    void TickDownedIgnore(bool self, bool partner)
    {
        static bool s_self = false, s_partner = false;
        static float s_since = 0.0f, s_next = 0.0f;
        const auto stamp = [](StringId64 who) {
            const uintptr_t ch = who && ENTITY::DOES_EXIST(who) ? static_cast<uintptr_t>(DcManager::LookupObject(who)) : 0;
            const int64_t now = Rd<int64_t>(Rd<uintptr_t>(ch + 0xD0) + 0x10);
            return now > 0 && Wr<int64_t>(ch + 0x380, now + static_cast<int64_t>(kIgnoreSec * 300.0f) * (1ll << 32));
        };
        const bool selfOk = self && stamp(SID("player")), copyOk = partner && stamp(LivePartnerCopy());
        if (self) g_weIgnoredTill = g_clock + kIgnoreSec;
        if (partner) g_copyIgnoredTill = g_clock + kIgnoreSec;
        if (self != s_self || partner != s_partner)
            TO1_LOG("[down-ai] ignored by NPCs: our player %s, the partner's copy %s\n", !self ? "no" : selfOk ? "YES" : "YES (not written)",
                !partner ? "no" : copyOk ? "YES" : "YES (not written)");
        if (self && !s_self) s_since = s_next = g_clock;
        s_self = self; s_partner = partner;
        if (!self || g_clock < s_next) return;
        s_next = g_clock + 0.25f;
        const uint64_t me = Rd<uint64_t>(static_cast<uintptr_t>(DcManager::LookupObject(SID("player"))) + 0xC0);
        for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
            if (!me || !npc || IsPuppet(npc) || !ENTITY::DOES_EXIST(npc) || IsDead(npc)) continue;
            // a boss's script forces it onto 'player at the start of the fight, and a forced target counts before the ignored test (exe+6CCE80).
            // Not one that was just forced onto the copy (HuntCopy): it turns with its next thought
            const auto a = g_aggro.find(npc);
            if (DC::Call<"npc-get-target">(npc) == me && (a == g_aggro.end() || a->second.target != coop::aggro::AggroTarget::Partner)) DC::Call<"npc-force-target">(npc, 0ull);
            // the strike that downed us may end, but a grab (his or ours) would never: 1 health is left and nobody can press a button
            if (g_clock - s_since >= 1.5f && coop::PairedWithPlayer(DC::Call<"npc-in-melee-with-player?">(npc), DC::Call<"characters-in-melee?">(npc, SID("player"), 0ull))) {
                net::engine::StopMeleeAction(SID("player"));
                DC::Call<"npc-abort-melee-action">(npc);
                TO1_LOG("[down-ai] %016llX still held our downed player: let go\n", static_cast<unsigned long long>(npc));
            }
        }
    }

    namespace {
        // partner, every frame: the follower copies are in script mode, so the engine treats them as off guard and
        // offered a grab from any side (awareness did not change that). While an alerted, unstunned host enemy
        // within 2.5 m faces our player, grab moves are switched off for this frame. Our current grab is left alone.
        void TickGrabBlock()
        {
            if (!g_localGrabNpc && !g_followers.empty()) {
                const Vector3 pp = LOCATOR::GET_TRANSFORM(SID("player")).Position;
                for (const auto& [npc, f] : g_followers) {
                    if (g_clientOwnedLocal.count(npc) != 0) continue;   // client-owned enemy uses real native combat rules
                    if (!f.hostAlert || f.hostStunned || g_clock - f.lastSeen > 1.0f) continue;
                    const Transform t = LOCATOR::GET_TRANSFORM(npc);
                    const float dx = pp.x - t.Position.x, dz = pp.z - t.Position.z;
                    const float d = std::sqrt(dx * dx + dz * dz);
                    if (!(d < coop::kGrabBlockDist) || std::fabs(pp.y - t.Position.y) > 1.5f) continue;   // NaN fails too
                    const float yaw = YawOf(t.Rotation);         // forward = (sin yaw, cos yaw) in x/z
                    const float facing = d > 0.01f ? (std::sin(yaw) * dx + std::cos(yaw) * dz) / d : 1.0f;
                    if (!coop::ShouldBlockGrab(f.hostAlert, f.hostStunned, d, facing) || IsDeadOrZeroHp(npc)) continue;
                    DC::Call<"player-disable-grab-melee-moves">();
                    DC::Call<"player-set-stealth-attack-cooldown">(SID("player"), 0.25f);   // also blocks stealth grab (exe+E784F0)
                    break;
                }
            }
        }

        // Friendly AI Companion Sync (both host & client in No Return encounters)
        void DespawnRemoteBuddy(const char* why)
        {
            if (!g_remoteBuddyCopySid) return;
            const StringId64 copy = g_remoteBuddyCopySid;
            g_remoteBuddyCopySid = 0;
            g_rbCopy.Publish(0); g_rbSid.store(0, std::memory_order_relaxed);
            const bool wasHidden = g_rbHidden;
            g_rbHidden = false;                            // (a new copy spawns with npc-set-ignore 0)
            if (g_rbMirror) {                              // our own companion stood in for the host's: its AI back, never killed
                g_rbMirror = false;
                if (ENTITY::DOES_EXIST(copy) && !IsDead(copy)) {
                    if (const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(copy)))
                        ClearGuardedEnemy(o, EnemyProcessId(o));
                    DropCombatPoseCaches(copy);
                    if (wasHidden) DC::Call<"npc-set-ignore">(copy, 0ull);
                    ReleaseTakeOver(copy, 0ull);
                }
                PublishFollowerPtrs();
                PublishGuardedEnemies();
                TO1_LOG("[companion] ours runs on its own again (%s)\n", why);
                return;
            }
            if (ENTITY::DOES_EXIST(copy)) {
                if (const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(copy)))
                    ClearGuardedEnemy(o, EnemyProcessId(o));
                DropCombatPoseCaches(copy);
                ENTITY::KILL_ENTITY(copy);
            }
            PublishFollowerPtrs();
            PublishGuardedEnemies();
            TO1_LOG("[companion] the copy of the partner's companion was removed (%s)\n", why);
        }

        void ClearBuddySyncState(const char* why)
        {
            DespawnRemoteBuddy(why);
            ClearAllMeleeBlocks();
            // what we last announced (g_localBuddySid / Look / Weapon / Flags) stays. Zeroed here, the next TickLocalBuddy in
            // the Hideout saw "none -> none" and never sent "gone": the partner kept a frozen copy of it (host 19:17:43-19:20:18).
            g_localBuddySentAt = -100.0f;
            g_localBuddyGrappler = 0;
            g_remoteBuddySenderSid = 0;
            g_remoteBuddyLook = 0;
            g_remoteBuddyWeapon = 0;
            g_remoteBuddyFlags = 0;
            g_remoteBuddyAlive = false;
            g_remoteBuddyHavePos = false;
            g_remoteBuddyLookStartMs = 0;
            g_remoteBuddySpawnNext = 0.0f;
        }

        // enemy AI leaves the real companion alone right now: Character_IsIgnoredByAi exe+1B05BF0 (char+0x379 bit 0x20, or a
        // timed ignore: stamp +0x380 != 0xC000000000000000 and [char+0xD0]+0x10 - stamp <= 0x9FFFFFFFF), set-invisible-to-npcs (+0x178
        // bit 1, exe+425320), or it is the DEFENDER of a melee (a struggle: AiTarget_ScoreOne exe+6CD649 drops a struggling buddy as
        // "<in struggle with other character>"). The partner's copy of it mirrors this with npc-set-ignore (TickRemoteBuddy).
        bool BuddyAiHidden(uintptr_t obj, StringId64 sid)
        {
            if (!obj) return false;
            const int64_t stamp = Rd<int64_t>(obj + 0x380);
            const uintptr_t clk = Rd<uintptr_t>(obj + 0xD0);
            const bool timed = stamp != static_cast<int64_t>(0xC000000000000000ull) && clk && Rd<int64_t>(clk + 0x10) - stamp <= 0x9FFFFFFFFll;
            return (Rd<uint8_t>(obj + 0x379) & 0x20) != 0 || timed || (Rd<uint64_t>(obj + 0x178) & 2) != 0
                || DC::Call<"character-in-melee-attack-as-defender?">(sid) == 1;
        }

        void TickLocalBuddy(float dt)
        {
            g_localBuddyAcc += dt;
            if (g_localBuddyAcc < 0.25f) return;
            g_localBuddyAcc = 0.0f;
            if (!net::session::IsRunning() || !net::session::IsConnected()) return;

            const bool inNr = coop::InNoReturn();
            StringId64 curSid = 0;
            uint64_t curLook = 0, curWpn = 0;
            uint8_t curFlags = 0;
            g_localBuddyGrappler = 0;

            if (inNr) {
                for (StringId64 b : FEDRA::GET_ALL_BUDDIES()) {
                    if (!b || IsPuppet(b) || !ENTITY::DOES_EXIST(b) || IsDead(b)) continue;
                    curSid = b;
                    break;
                }
                // Yara's paired Lev in Hideout/encounters spawns as base c-lev-1 even if not yet in all-buddy-npcs
                if (!curSid) {
                    const StringId64 levBase = SID("lev");    // c-lev-1 is the spawner; its spawn is named "lev"
                    if (!IsPuppet(levBase) && ENTITY::DOES_EXIST(levBase) && !IsDead(levBase))
                        curSid = levBase;
                }
                if (curSid) {
                    const uintptr_t obj = static_cast<uintptr_t>(DcManager::LookupObject(curSid));
                    if (obj) curLook = Rd<uint64_t>(obj + 0x180);   // verified in get-object-look (exe+D45DF6)
                    if (!curLook) curLook = DC::Call<"get-object-look">(curSid, 0ull);
                    curWpn = WeaponOf(curSid);
                    curFlags = coop::kBuddyFlagAlive;
                    if (WeaponInHand(curSid)) curFlags |= coop::kBuddyFlagArmed;
                    if (BuddyAiHidden(obj, curSid)) curFlags |= coop::kBuddyFlagAiHidden;
                    const bool inMelee = DC::Call<"character-in-melee-attack?">(curSid) != 0
                        || MELEE::GET_CURRENT_MELEE_ACTION(curSid) != 0;
                    if (inMelee) {
                        curFlags |= coop::kBuddyFlagInMelee;
                        const Transform bt = LOCATOR::GET_TRANSFORM(curSid);
                        const float bp[3] = { bt.Position.x, bt.Position.y, bt.Position.z };
                        for (StringId64 e : FEDRA::GET_ALL_ENEMIES()) {
                            if (!e || IsPuppet(e) || !ENTITY::DOES_EXIST(e) || IsDead(e)) continue;
                            if (MELEE::GET_CURRENT_MELEE_ACTION(e) == 0 && DC::Call<"character-in-melee-attack?">(e) == 0) continue;
                            const Transform et = LOCATOR::GET_TRANSFORM(e);
                            const float ep[3] = { et.Position.x, et.Position.y, et.Position.z };
                            if (Dist3(bp, ep) < 2.5f) { g_localBuddyGrappler = e; break; }
                        }
                    }
                }
            }

            if (coop::ShouldSendBuddyUpdate(g_localBuddySid, g_localBuddyLook, g_localBuddyWeapon, g_localBuddyFlags,
                                            curSid, curLook, curWpn, curFlags, g_clock - g_localBuddySentAt)) {
                if (curSid != g_localBuddySid) {
                    TO1_LOG("[companion] ours is %s (%016llX, look %016llX)\n", curSid ? "here" : "gone", static_cast<unsigned long long>(curSid), static_cast<unsigned long long>(curLook));
                }
                g_localBuddySid = curSid;
                g_localBuddyLook = curLook;
                g_localBuddyWeapon = curWpn;
                g_localBuddyFlags = curFlags;
                g_localBuddySentAt = g_clock;
                CoopBuddyEvent evt{ curSid, curLook, curWpn, curFlags };
                net::session::SendEvent(NEVT_COOP_BUDDY, evt);
            }
        }

        // a living companion of OUR world carries the partner's companion's name (buddies are named by character: "yara",
        // "manny", "lev"). Both PCs then drew the same buddy for the card (characters of one side share a pool).
        bool OwnBuddyNamed(StringId64 sid)
        {
            if (!sid || !ENTITY::DOES_EXIST(sid) || IsDead(sid)) return false;
            if (sid == g_remoteBuddyCopySid) return g_rbMirror;
            if (IsPuppet(sid)) return false;
            if (sid == g_localBuddySid || sid == SID("lev")) return true;   // our announced one; c-lev-1's spawn (Yara's Lev), as TickLocalBuddy
            for (StringId64 b : FEDRA::GET_ALL_BUDDIES()) if (b == sid) return true;
            return false;
        }

        // the copy holds the real one's weapon, in hand or put away as it is there. Its AI is off and c-lev-1 starts "holstered" with a
        // bow and a dagger: npc-weapon-up (a gesture) and npc-request-melee-weapon never drew it, npc-holster-weapon (exe+63DC40) does.
        void TickRemoteBuddyWeapon()
        {
            if (g_clock < g_remoteBuddyWpnNext) return;
            g_remoteBuddyWpnNext = g_clock + 0.1f;
            const StringId64 npc = g_remoteBuddyCopySid;
            const uint64_t want = g_remoteBuddyWeapon;
            uint64_t held = WeaponOf(npc);
            if (held != want && want) {                    // one it carries (Lev's own bow / dagger), else nothing happens
                DC::Call<"npc-set-primary-weapon">(npc, want, 1ull);
                held = WeaponOf(npc);
            }
            if (held != want && !g_rbMirror) {             // a mirror is our own companion: it keeps its weapons
                for (int i = 0; i < 4 && held; ++i) {      // each call takes only the current one
                    DC::Call<"npc-destroy-weapon">(npc);
                    held = WeaponOf(npc);
                }
                if (want && coop::WeaponArtReady(want)) {
                    DC::Call<"npc-give-weapon">(npc, want, 999ull, 1ull);
                    held = WeaponOf(npc);
                }
                if (held != want) {
                    g_remoteBuddyWpnNext = g_clock + g_remoteBuddyWpnWait;
                    g_remoteBuddyWpnWait = (std::min)(g_remoteBuddyWpnWait * 2.0f, 30.0f);
                } else g_remoteBuddyWpnWait = 1.0f;
            }
            const bool armed = (g_remoteBuddyFlags & coop::kBuddyFlagArmed) != 0;
            bool inHand = DC::Call<"npc-has-weapon-in-hand?">(npc) != 0;
            if (held && inHand != armed) {                 // mode 4 = at once, without the AI
                DC::Call<"npc-holster-weapon">(npc, 4ull, armed ? 0ull : 1ull, 0.0f, 0ull);
                inHand = DC::Call<"npc-has-weapon-in-hand?">(npc) != 0;
            }
            if (g_remoteBuddyNockAt > 0.0f && g_clock >= g_remoteBuddyNockAt) {   // the real one takes it in an animation event the copy
                g_remoteBuddyNockAt = 0.0f;                                       // does not play; a drawn bow gets one (exe+67DBB0 attach-arrow)
                if (inHand) for (const uint64_t away : { 1ull, 0ull }) DC::Call<"npc-holster-weapon">(npc, 4ull, away, 0.0f, 0ull);
            }
            if (g_remoteBuddyWpnSaid == (held ^ uint64_t(inHand))) return;
            g_remoteBuddyWpnSaid = held ^ uint64_t(inHand);
            static int s_logs = 0;
            if (++s_logs <= 400)
                TO1_LOG("[companion] the copy holds %016llX: in hand %s (attached at %016llX; the real one holds %016llX: %s)\n",
                    static_cast<unsigned long long>(held), inHand ? "yes" : "no",
                    static_cast<unsigned long long>(net::engine::GetWeaponAttachPoint(net::engine::GetCharacterWeaponGuarded(static_cast<uintptr_t>(DcManager::LookupObject(npc))))),
                    static_cast<unsigned long long>(want), armed ? "yes" : "no");
        }

        void TickRemoteBuddy(float dt)
        {
            const bool inNr = coop::InNoReturn();
            const coop::RemoteBuddyPlan plan = (inNr && g_remoteBuddyAlive && g_remoteBuddySenderSid)
                ? coop::PlanRemoteBuddy(net::session::IsHost(), OwnBuddyNamed(g_remoteBuddySenderSid)) : coop::RemoteBuddyPlan::SpawnCopy;
            if (!inNr || !g_remoteBuddyAlive || !g_remoteBuddySenderSid) {
                if (g_remoteBuddyCopySid) DespawnRemoteBuddy(!inNr ? "left No Return" : "partner companion gone");
            }
            else if (plan == coop::RemoteBuddyPlan::NoCopy) {   // host: the client's companion is ours too: no second one here
                if (g_remoteBuddyCopySid) DespawnRemoteBuddy("the partner's companion is also ours here");
            }
            else if (plan == coop::RemoteBuddyPlan::AdoptOwnAsMirror) {   // client: ours becomes the host's (one, not two)
                if (g_remoteBuddyCopySid != g_remoteBuddySenderSid) {
                    if (g_remoteBuddyCopySid) DespawnRemoteBuddy("the host's companion is also ours here");
                    g_remoteBuddyCopySid = g_remoteBuddySenderSid;
                    g_rbMirror = true;
                    g_remoteBuddyWpnSaid = 1;
                    g_remoteBuddyWpnNext = 0.0f;
                    TakeOver(g_remoteBuddyCopySid);
                    PublishFollowerPtrs();
                    PublishGuardedEnemies();
                    TO1_LOG("[companion] the host has the same companion: ours follows the host's\n");
                }
            }
            else if (coop::ShouldSpawnRemoteBuddyCopy(true, coop::InNoReturnHub(), g_remoteBuddyAlive, g_remoteBuddySenderSid,
                                                      g_remoteBuddyCopySid != 0 && ENTITY::DOES_EXIST(g_remoteBuddyCopySid),
                                                      g_remoteBuddyHavePos)) {
                if (g_remoteBuddyCopySid) { DespawnRemoteBuddy("stale copy"); g_remoteBuddyStaleAt = g_clock; }
                // after our level change wait for a buddy event sent from the partner's new level (heartbeat 2 s). The last
                // one still said "alive": both PCs spawned the partner's Manny / Tommy in the Hideout and killed it 30-450 ms later
                // when "companion gone" came (host 18:29:32.671 -> .701, client 18:29:32.673 -> 33.119), in the level-arrival hitch frames.
                if (g_clock >= g_remoteBuddySpawnNext && g_remoteBuddyRxAt > g_remoteBuddyStaleAt && DC::Call<"get-spawner", Spawner>(SID("c-lev-1"))) {
                    const uint64_t nowMs = GetTickCount64();
                    if (g_remoteBuddyLookStartMs == 0) g_remoteBuddyLookStartMs = nowMs;
                    bool useRealLook = false;
                    bool readyToSpawn = true;
                    if (g_remoteBuddyLook != 0) {
                        if (coop::nrlook::PrepareBuddyLook(g_remoteBuddyLook, g_remoteBuddyLookStartMs, nowMs)) {
                            useRealLook = true;
                        } else if (nowMs - g_remoteBuddyLookStartMs < coop::nrlook::kPartnerLookTimeoutMs) {
                            readyToSpawn = false;          // wait briefly while companion Look2 streams in
                        }
                    }
                    if (readyToSpawn) {
                        g_remoteBuddySpawnNext = g_clock + 1.0f;
                        Vector3 pos{ 0.0f, 0.0f, 0.0f };
                        Quaternion rot{ 0.0f, 0.0f, 0.0f, 1.0f };
                        if (g_remoteBuddyHavePos) {
                            pos = Vector3{ g_remoteBuddyPos[0], g_remoteBuddyPos[1], g_remoteBuddyPos[2] };
                            rot = Quaternion{ g_remoteBuddyRot[0], g_remoteBuddyRot[1], g_remoteBuddyRot[2], g_remoteBuddyRot[3] };
                        } else {
                            const Transform pt = LOCATOR::GET_TRANSFORM(SID("player"));
                            pos = Vector3{ pt.Position.x + 1.5f, pt.Position.y, pt.Position.z };
                            rot = pt.Rotation;
                        }
                        // use SpawnExtraBuddyCopy (sets kMultiSpawn on c-lev-1 so it creates a fresh copy
                        // and never collides with Yara's own c-lev-1 or the partner player puppet).
                        const StringId64 copy = coop::SpawnExtraBuddyCopy(pos, rot, useRealLook ? g_remoteBuddyLook : 0ull);
                        if (copy && ENTITY::DOES_EXIST(copy)) {
                            g_remoteBuddyCopySid = copy;
                            g_remoteBuddyWpnSaid = 1;
                            g_remoteBuddyWpnNext = 0.0f;
                            g_remoteBuddyWpnWait = 1.0f;
                            NPC::SET_FACTION_ID(copy, Faction::Buddy);
                            DC::Call<"npc-set-ignore">(copy, 0ull);              // enemies perceive / target it like a real buddy
                            DC::Call<"set-object-invisible-to-ai">(copy, 0ull);  // (no ignore / invisibility left from c-lev-1, as net-player.cpp
                            DC::Call<"set-invisible-to-npcs">(copy, 0ull);       // does for the partner; the buddy bit +0x9FC stays: it IS a buddy)
                            TakeOver(copy);
                            DC::Call<"npc-disable-melee">(copy);
                            PublishFollowerPtrs();
                            PublishGuardedEnemies();
                            TO1_LOG("[companion] made a copy of the partner's companion (look %016llX%s)\n",
                                static_cast<unsigned long long>(g_remoteBuddyLook), useRealLook ? "" : ", not loaded: another character is shown");
                        }
                    }
                }
            }

            if (g_remoteBuddyCopySid && ENTITY::DOES_EXIST(g_remoteBuddyCopySid) && !IsDead(g_remoteBuddyCopySid)) {
                // Keep visual copy immortal (real death arrives via NEVT_COOP_BUDDY flags=0)
                if (ENTITY::GET_HEALTH(g_remoteBuddyCopySid) < 90.0f) ENTITY::SET_HEALTH(g_remoteBuddyCopySid, 100.0f);
                // not for a mirror - our own HOLDOUT manager already counts hits on it (a relay would count them twice)
                if (const uintptr_t o = g_rbMirror ? 0 : static_cast<uintptr_t>(DcManager::LookupObject(g_remoteBuddyCopySid))) {   // hit relay hooks
                    g_rbEpoch.store(g_encEpoch, std::memory_order_relaxed);
                    g_rbSid.store(g_remoteBuddyCopySid, std::memory_order_relaxed);
                    g_rbCopy.Publish(o);
                }
                if (HoldoutHere()) {                       // both buddies are defended (one pool): as strong as the game draws our own (0 in the zone, 0.66 outside)
                    const float a = floatFromUint64(DC::Call<"get-float">(0x329CE4A245F15F87ull, kHoMgr));
                    NPC::HIGHLIGHT(g_remoteBuddyCopySid, 1.0f, 1.0f, 1.0f, a > 0.0f ? (std::min)(a, 0.66f) : 0.0f);
                }
                if (((g_remoteBuddyFlags & coop::kBuddyFlagAiHidden) != 0) != g_rbHidden) {   // enemies here leave the copy alone
                    g_rbHidden = !g_rbHidden;                  // exactly while the partner's enemies leave the real companion alone
                    DC::Call<"npc-set-ignore">(g_remoteBuddyCopySid, g_rbHidden ? 1ull : 0ull);
                }
                TickRemoteBuddyWeapon();
                // Place smoothly at streamed 30 Hz transform
                if (g_remoteBuddyHavePos) {
                    const Transform curT = LOCATOR::GET_TRANSFORM(g_remoteBuddyCopySid);
                    float cur[3] = { curT.Position.x, curT.Position.y, curT.Position.z };
                    const float off = Dist3(cur, g_remoteBuddyPos);
                    const float fdt = dt > 0.0f ? dt : 1.0f / 60.0f;
                    const bool played = g_remoteBuddySpeed >= 0.0f;   // a played spot is smooth already: on it, so the feet stay with the joints
                    const float a = played ? 1.0f : (std::min)(1.0f, fdt * 22.0f);
                    if (off > coop::kCombatSnapDist) memcpy(cur, g_remoteBuddyPos, sizeof cur);
                    else if (played) StepToward(cur, g_remoteBuddyPos, (std::max)(g_remoteBuddySpeed * 2.0f, 12.0f) * fdt);
                    else for (int i = 0; i < 3; ++i) cur[i] += (g_remoteBuddyPos[i] - cur[i]) * a;
                    const float curRot[4] = { curT.Rotation.x, curT.Rotation.y, curT.Rotation.z, curT.Rotation.w };
                    float rot[4];
                    posemap::NlerpShortest(curRot, g_remoteBuddyRot, a, rot);   // eased like the position (turned in raw 30 Hz steps)
                    LOCATOR::SET_OBJECT_LOCATOR(g_remoteBuddyCopySid, MEMORY::ALLOC_BOUND_FRAME(
                        Vector3{ cur[0], cur[1], cur[2] }, Quaternion{ rot[0], rot[1], rot[2], rot[3] }));
                }
            }

            // disable paired melee on any non-locally-owned enemy actively grappling the partner's
            // companion (or held by g_rvNpc) so hitting it never locks up our look controls.
            g_remoteBuddyMeleeGuardAcc += dt;
            if (g_remoteBuddyMeleeGuardAcc >= 0.1f) {
                g_remoteBuddyMeleeGuardAcc = 0.0f;
                const bool buddyInMelee = g_remoteBuddyAlive && g_remoteBuddyHavePos
                    && (g_remoteBuddyFlags & coop::kBuddyFlagInMelee) != 0;
                std::unordered_set<StringId64> wantBlock;
                if (g_rvNpc && ENTITY::DOES_EXIST(g_rvNpc) && !IsDead(g_rvNpc)) wantBlock.insert(g_rvNpc);
                if (buddyInMelee) {
                    for (const auto& [npc, f] : g_followers) {
                        (void)f;
                        if (!npc || !ENTITY::DOES_EXIST(npc) || IsDead(npc)) continue;
                        if (npc == g_localGrabNpc) continue;   // never pull an enemy out of our own player's move
                        const bool locallyOwned = net::session::IsHost()
                            ? (g_clientOwnedHost.count(npc) == 0)
                            : (g_clientOwnedLocal.count(npc) != 0);
                        const Transform et = LOCATOR::GET_TRANSFORM(npc);
                        const float ep[3] = { et.Position.x, et.Position.y, et.Position.z };
                        const bool nearBuddy = Dist3(ep, g_remoteBuddyPos) < 2.5f;
                        if (coop::ShouldDisableMeleeOnPartnerGrabbedEnemy(npc == g_rvNpc, nearBuddy, locallyOwned))
                            wantBlock.insert(npc);
                    }
                }
                for (StringId64 npc : wantBlock) SetEnemyMeleeBlocked(npc, true);
                std::vector<StringId64> toRestore;
                for (StringId64 npc : g_meleeDisabledNpcs) if (wantBlock.count(npc) == 0) toRestore.push_back(npc);
                for (StringId64 npc : toRestore) SetEnemyMeleeBlocked(npc, false);
            }
        }

    }

    // Never dispatch a pending kill into another encounter or keep a stale capture object.
    static void ClearEnemyStreams()
    {
        EndPulled();
        g_victimOrder = {};
        g_combatOrder.clear();
        g_rvDeadAt.clear();
        g_vpIsGrab = false;
        g_localGrabNpc = 0;
        DiscardEnemyShots();
        {
            std::lock_guard<std::mutex> lk(g_enemyIdsLock);
            g_enemyIds.clear();
        }
        g_enemyIdsStale = true;
        StopTxEnemyAnim();
        StopRxEnemyAnim();
        if (g_vpNpc) {
            NetSetVictimCaptureObj(0);
            g_vpNpc = 0;
        }
        if (g_rvNpc) {
            NetClearRemoteVictimPose();
            net::hooks::SetGuardedReplayEnemy(0);
            g_rvNpc = 0;
        }
        if (g_rvDying) { NetClearRemoteVictimPose(); g_rvDying = 0; }   // the killed copy's held pose
        for (int k = 0; k < kStreams; ++k) {
            if (g_csNpc[k]) { NetSetCombatPoseObj(k, 0); g_csNpc[k] = 0; g_csObj[k] = 0; g_csPid[k] = 0; }
            StopRxCombat(k);
        }
    }

    void Reset()
    {
        KeepRound();
        ReleaseAllInert();
        ClearAllAggro();
        ResetLightning(true);
        ClearEnemyStreams();
        g_lastPartnerShot.fill({});
        g_lastBulletReact.clear();
        g_nrMismatchLogged.clear();
        g_nrSidLogged.clear();
        g_sidLogNext = 0.0f;
        g_known.clear();
        g_dogCache.clear();
        g_missingSince.clear();
        g_dmgAccum = 0.0f;
        g_posAccum = 0.0f;
        UnhideAllUnclaimed("session reset");
        g_partnerPreKilled.clear();
        g_preKillLogs = 0;
        g_followers.clear();
        g_hostClaimed.clear();                             // H4
        g_deadHereSince.clear();
        for (auto& p : g_followerPtrs) p.store(0, std::memory_order_relaxed);
        for (auto& p : g_followerPids) p.store(0, std::memory_order_relaxed);
        ClearAllGuardedEnemies();
        g_alive = AliveSnap{};
        g_spawnTries.clear();
        g_nextReconcile = 0.0f;
        // a host that leaves the lobby mid-HOLDOUT (before TickHoldoutClient's 3 s fallback) left our defense manager on its spawn gate
        RestoreHoldoutGate();
        if (g_encEpoch) WaveClockUnpause();
        g_encEpoch = 0;
        g_publishedEpoch.store(0, std::memory_order_release);
        g_hostEnemyWeapon.clear();
        g_hoTx = CoopHoldoutEvent{}; g_hoRx = CoopHoldoutEvent{}; g_hoRxAt = -100.0f;
        g_hoDoneAt = -1.0f; g_hoForced = false; g_hoGate = {};
        g_hoLastHp = kHoNoHp; g_hoOwnDmg = g_hoOwnDmgSent = g_hoPeerDmg = 0; g_hoOwnDmgAt = -100.0f; g_hoPeerPending = 0; g_hoRelayN = 0;
        for (auto& r : g_bossIgc) r = BossIgcRt{};        // boss cinematics start over
        g_bossDeathNpc = 0; g_bossPollNext = 0.0f;
        g_sg = {};
        g_eeTx = g_eeRx = g_eeLogged = g_eeWonTx = g_eeDecided = false; g_eeRxAt = g_eeWonAt = -1.0f; g_eeDone = 0;
        g_huTx = CoopHuntedEvent{}; g_huRx = CoopHuntedEvent{}; g_huRxAt = -100.0f; g_huFixLogs = 0;
        g_huMissing = 0; g_huMissingAt = -100.0f; g_huCaughtUp.clear();
        g_stRxAny = false; g_stPrevOn = false; g_stPrev = 0.0f; g_tlTx = CoopTimeLimitEvent{}; g_tlRx = CoopTimeLimitEvent{}; g_tlRxAt = -100.0f; g_tlFixLogs = 0;
        g_wcPeerWant = g_wcHeld = g_wcWantTx = g_wcEscaped = false; g_wcPeerAt = g_wcWantTxAt = g_wcLocalOffAt = -100.0f; g_wcPhaseTx = 0;
        g_wcDoorAt = -1.0f;
        g_wcTx = CoopWaveClockEvent{}; g_wcRx = CoopWaveClockEvent{}; g_wcRxAt = -100.0f; g_wcStaleSince = -1.0f; g_wcFixLogs = 0;
        g_ownedDeadLocal.clear();
        g_rxWeapon.clear();
        g_weaponAccum = 0.0f;
        g_waveDiffLooks = 0;
        g_crRigMismatch.clear();
        g_vpIsGrab = false;
        g_localGrabNpc = 0;
        g_clientOwnedHost.clear();
        g_clientOwnedLocal.clear();
        ClearStatus();
        g_authLogs = 0;
        ClearBuddySyncState("session reset");
        { std::lock_guard<std::mutex> lk(g_localHitsLock); g_localHits.clear(); }
        { std::lock_guard<std::mutex> lk(g_throwLock); g_throwQueueN = 0; }
        for (auto& u : g_throwReplayUntil) u.store(0, std::memory_order_relaxed);
    }

    void ForgetRound() { g_keptEpoch = 0; g_seenBefore.clear(); }

    void SetEncounterEpoch(uint32_t epoch)
    {
        if (epoch == g_encEpoch) return;
        const bool late = !g_encEpoch && net::session::IsHost();   // no round so far: the line may have been down while this level loaded
        KeepRound();
        if (epoch > g_keptEpoch) ForgetRound();
        ResetLightning(!epoch);
        g_lastPartnerShot.fill({});
        if (!epoch) { RestoreHoldoutGate(); WaveClockUnpause(); }   // partner reset may precede session teardown
        ClearEnemyStreams();
        if (!epoch) ReleaseAllInert();                     // the partner is gone: nothing stays switched off
        else g_inert.clear();                              // a new round (the last level's enemies are gone)
        g_encEpoch = epoch;
        g_wcTx = {}; g_wcRx = {}; g_wcTxNext = 0.0f;
        g_wcRxAt = g_wcTxAt = -100.0f; g_wcStaleSince = -1.0f;
        g_wcSeq = g_wcStaleWave = g_wcPeerSeq = g_wcPeerMode = g_wcPeerPhase = 0; g_wcFixLogs = 0;
        g_publishedEpoch.store(epoch, std::memory_order_release);
        g_crRigMismatch.clear();                           // a new round gets new enemies
        g_lastBulletReact.clear();
        g_clientOwnedHost.clear();
        g_clientOwnedLocal.clear();
        ClearStatus();
        g_authLogs = 0;
        ClearBuddySyncState("encounter changed");
        { std::lock_guard<std::mutex> lk(g_localHitsLock); g_localHits.clear(); }
        { std::lock_guard<std::mutex> lk(g_throwLock); g_throwQueueN = 0; }
        for (auto& u : g_throwReplayUntil) u.store(0, std::memory_order_relaxed);
        g_known.clear();
        if (late)                                          // who died before it: on the list of the dead, or the guest's stay parked, invisible
            for (StringId64 npc : g_nrSidLogged) if (ENTITY::DOES_EXIST(npc) && IsDead(npc)) g_known[npc] = { 0.0f, true };
        g_dogCache.clear();
        ClearAllAggro();
        UnhideAllUnclaimed("encounter changed");
        g_partnerPreKilled.clear();                           // kills are per encounter
        g_preKillLogs = 0;
        g_followers.clear();
        g_hostClaimed.clear();                             // H4
        g_deadHereSince.clear();
        for (auto& p : g_followerPtrs) p.store(0, std::memory_order_relaxed);
        for (auto& p : g_followerPids) p.store(0, std::memory_order_relaxed);
        ClearAllGuardedEnemies();
        g_alive = AliveSnap{};
        g_missingSince.clear();
        g_spawnTries.clear();
        // Wave copies are named <spawner>-<n>; re-log them per encounter (the counter may reset).
        g_nrSidLogged.clear();
        g_sidLogNext = 0.0f;
        g_nrMismatchLogged.clear();
        g_hostEnemyWeapon.clear();                         // a new round sends every weapon again
        g_hoTx = CoopHoldoutEvent{}; g_hoRx = CoopHoldoutEvent{}; g_hoRxAt = -100.0f;
        g_hoDoneAt = -1.0f; g_hoForced = false; g_hoGate = {};
        g_hoLastHp = kHoNoHp; g_hoOwnDmg = g_hoOwnDmgSent = g_hoPeerDmg = 0; g_hoOwnDmgAt = -100.0f; g_hoPeerPending = 0; g_hoRelayN = 0;
        for (auto& r : g_bossIgc) r = BossIgcRt{};        // boss cinematics start over
        g_bossDeathNpc = 0; g_bossPollNext = 0.0f;
        g_sg = {};
        g_eeTx = g_eeRx = g_eeLogged = g_eeWonTx = g_eeDecided = false; g_eeRxAt = g_eeWonAt = -1.0f; g_eeDone = 0;
        g_huTx = CoopHuntedEvent{}; g_huRx = CoopHuntedEvent{}; g_huRxAt = -100.0f; g_huFixLogs = 0;
        g_huMissing = 0; g_huMissingAt = -100.0f; g_huCaughtUp.clear();
        g_stRxAny = false; g_stPrevOn = false; g_stPrev = 0.0f; g_tlTx = CoopTimeLimitEvent{}; g_tlRx = CoopTimeLimitEvent{}; g_tlRxAt = -100.0f; g_tlFixLogs = 0;
        g_wcPeerWant = g_wcHeld = g_wcWantTx = g_wcEscaped = false; g_wcPeerAt = g_wcWantTxAt = g_wcLocalOffAt = -100.0f; g_wcPhaseTx = 0;
        g_wcDoorAt = -1.0f;
        g_ownedDeadLocal.clear();
        g_rxWeapon.clear();
        g_waveDiffLooks = 0;
        TO1_LOG("[enemies] encounter %u: enemy lists cleared\n", epoch);
    }

    uint32_t EncounterEpoch() { return g_publishedEpoch.load(std::memory_order_acquire); }

    void Tick(float dt)
    {
        if (!(dt > 0.0f) || dt > 1.0f) return;             // paused / loading
        RefreshClockRoute();
        {   // the partner joined the same round again, or missed state in a long line cut: what we send only once goes out again
            static coop::wavecopy::ClockRoute told;
            static float next = 0.0f;                          // given up one by one while the partner stays away: one answer for many
            if (g_clock >= next && told.Changed(net::session::StateGeneration())) {
                next = g_clock + 5.0f;
                g_hostEnemyWeapon.clear();
                for (auto& [npc, tx] : g_statusTx) tx = { 0xff, 0.f };   // the current value, "fire out" too
                for (auto& [npc, s] : g_gore) s.again = true;
                g_sg.tx = 0;
                g_eeTx = g_eeWonTx = false;
            }
        }
        g_clock += dt;
        if (coop::InNoReturnHub()) {   // one-shot round-end edges die in the Hideout; the epoch only moves at the next barrier,
            // after the next encounter has loaded, and a stale host edge there force-won it at once ("RUN COMPLETE" on arrival)
            g_eeTx = g_eeRx = g_eeLogged = g_eeWonTx = false; g_eeRxAt = g_eeWonAt = -1.0f; g_eeDone = 0;
            g_sg = {};                                 // same for CAPTURE: a stale safe-open opened the next safe
            g_hoGate = {};                // HOLDOUT: the last level's own targets were restored into the next manager in the gap
        }
        {   // the partner's win counts for 20 s at most: an enemy that never spawned there can end the client's encounter far too early
            const bool won = FightWon(), ours = g_eeTx || won;
            if (won && !g_eeWonTx) {
                g_eeWonTx = true;
                net::session::SendEvent(NEVT_COOP_ENC_END, CoopEncEndEvent{ g_encEpoch, 2 });
                TO1_LOG("[enc-end] the fight is won here: nothing can hurt us any more -> partner told (encounter %u)\n", g_encEpoch);
            }
            g_eeDecided = ours || (g_eeWonAt >= 0.0f && g_clock - g_eeWonAt < 20.0f)
                || (g_eeRx && coop::EncEndStepDue(g_clock - g_eeRxAt) < coop::EncEndStep::ForceEncounter);
        }
        TickRunOn();            // before anything that tells an enemy whom to hunt
        TickTxEnemyAnim();      // first: a melee victim must be known before TickDamage sees it die
        TickLocalGrab();        // stream live grabs from either player
        TickPulled();
        TickLocalBulletHits();  // send real hit-zone metadata before TickDamage sends HP
        TickEnemyThrows();      // enemy throws of the enemies whose AI runs here
        TickCombatPlayout(dt);  // before the companion and the followers are placed
        TickLocalBuddy(dt);     // detect & announce our No Return AI companion before TickCombatStream
        TickRemoteBuddy(dt);    // spawn/pose partner's AI companion & guard conflicting paired melee
        TickBossIgc();          // boss cinematic holds / forcing, before the streams, followers and damage tick read them
        TickVictimPose();
        TickRxVictimPose(dt);
        // Consume partner kills before a newly spawned host NPC can be
        // selected for a combat stream, including frames above 60 Hz.
        const bool pendingHostKills = !g_partnerPreKilled.empty() && net::session::IsHost();
        if (pendingHostKills) TickDamage(dt);
        TickCombatStream();
        TickRxCombat();
        if (!pendingHostKills) TickDamage(dt);
        TickRxEnemyAnim();
        {   // "invisible enemies" shows an enemy only in a melee with OUR player (npc-in-melee-with-player?). One in a
            // melee / grab / execution with the PARTNER (replayed here) gets the card's own reveal (flash + 0.7 s fade; re-sent once it ended)
            static float s_revealAt = 0.0f;
            if ((g_rxAnimNpc || g_rvNpc || g_pulled.him) && (g_clock - s_revealAt >= 0.1f || g_clock < s_revealAt)) {
                s_revealAt = g_clock;
                if (g_pulled.him) RevealInvisibleCopy(g_pulled.npc);      // the game's own rescue: with the partner's copy, no longer with us
                RevealInvisibleCopy(g_rxAnimNpc);
                if (g_rvNpc != g_rxAnimNpc) RevealInvisibleCopy(g_rvNpc);
            }
        }
        TickCapture();                                     // both roles
        // the fight is won here or the partner's encounter is, but ours is still in 'encounter: a leftover enemy, blast or fire must not kill us
        // (the partner is invincible in its post-flow, so the runs would split). The post-flow's own per-frame request (exe+426D30,
        // 'script key, ~30 ms life) lapses by itself once our manager leaves 'encounter (at the latest the +20 s step).
        if (EncounterDecided() && coop::InNoReturn() && !coop::InNoReturnHub() && g_encEpoch && ENTITY::DOES_EXIST(kEmMgr)
            && static_cast<StringId64>(DC::Call<"get-script-state">(kEmMgr)) == kEmEncounter)
            DC::Call<"set-player-invincible">();
        TickEncEnd();                                      // both send, the client acts
        // TickEncEnd may cull leftovers. Sample lazily after it, and keep this
        // roster local to this tick. Damage and melee use their own earlier reads.
        EnemyRoster roster;
        TickStatus(dt, roster);                                    // both roles, the enemies whose AI runs here (+ copies' ignite requests)
        TickGore(dt);                                      // both roles, every enemy (gore lands where the shot hit)
        TickSlowTime();                                    // both roles
        TickLightning();                                   // both roles (host sends, client follows)
        TickWaveClockDoor();                               // both roles (the follower's exit door)
        if (net::session::IsHost()) {
            TickHostPositions(dt, roster);
            TickHoldoutHost();
            TickHuntedHost();
            TickTimeLimitHost();
            TickWaveClockHost();
            static float s_nextIds = 0.0f;
            if (g_clock >= s_nextIds || g_enemyIdsStale) { s_nextIds = g_clock + 0.5f; RefreshEnemyIds(roster); }   // at once after a hand-off
            FlushEnemyShots();
            TickHostWeapons(dt, roster);
            TickAggroSplit(dt, roster);                            // split-authority
            if (!g_clientOwnedHost.empty() || !g_followers.empty()) TickFollowers(dt);   // host follows client-owned enemies
        }
        else {
            // Client parking and local ownership changes can alter membership.
            roster = EnemyRoster{};
            TickUnclaimedEnemies(dt);                      // before TickFollowers, so an early spawn is parked before it can glide
            TickFollowers(dt);
            TickHoldoutClient();
            TickHuntedClient();
            TickTimeLimitClient();
            TickWaveClockClient();
            TickArcadeClient();
            TickSuperSlaverClient();
            if (!g_clientOwnedLocal.empty()) {             // client-owned enemies send gunfire to host
                static float s_nextClientIds = 0.0f;
                if (g_clock >= s_nextClientIds || g_enemyIdsStale) { s_nextClientIds = g_clock + 0.5f; RefreshEnemyIds(roster); }   // at once after a hand-off
                FlushEnemyShots();
                TickHostWeapons(dt, roster);                       // client-owned enemies' weapons -> host
            }
            else {                                         // we own none: the ring holds only our followers' replays of the host's
                if (g_enemyIdsStale) RefreshEnemyIds(roster);    // shots. Left there, the next take flushed up to 32 old ones: those of the taken
                if (g_localBuddySid) FlushEnemyShots();   // our AI companion's shots; the replays map to nothing
                else DiscardEnemyShots();   // enemy went back to the host as its gunfire (phantom shots there)
            }
            TickGrabBlock();
            TickFoeClient(dt);
            if (g_clock >= g_nextReconcile) {
                const bool placed = coop::IsPlacedWithHost();
                if (placed) { g_nextReconcile = g_clock + 2.0f; Reconcile(); }
                // not placed, so Reconcile does not run; still show the wave pairing
                else if (g_alive.have) { g_nextReconcile = g_clock + 2.0f; LogWaveSync(); }
            }
        }
        TickStands();
        LogNoReturnEnemySids();
    }

    void OnHostState(const uint8_t* data, size_t size)
    {
        if (!EpochOk(data, size, __func__)) return;
        if (size < offsetof(CoopEnemiesPayload, enemies)) return;
        uint16_t count = 0;
        memcpy(&count, data, sizeof(count));
        const size_t need = offsetof(CoopEnemiesPayload, enemies) + static_cast<size_t>(count) * sizeof(CoopEnemyState);
        if (count > kMaxCoopEnemyStates || size < need) return;
        const bool inNrEnc = coop::InNoReturn() && !coop::InNoReturnHub();
        for (uint16_t i = 0; i < count; ++i) {
            CoopEnemyState s;
            memcpy(&s, data + offsetof(CoopEnemiesPayload, enemies) + i * sizeof(CoopEnemyState), sizeof(s));
            if (!s.npc || IsPuppet(s.npc) || !SaneNumber(s.pos[0]) || !SaneNumber(s.pos[1]) ||
                !SaneNumber(s.pos[2]) || !std::isfinite(s.yaw) || std::fabs(s.yaw) > 7.0f) continue;   // a huge yaw hangs WrapAngle
            if (!ENTITY::DOES_EXIST(s.npc)) {              // not spawned on this machine (yet)
                if (inNrEnc && !(s.flags & 1) && !g_known.count(s.npc) && !g_nrSidLogged.count(s.npc) &&
                    !g_hostClaimed.count(s.npc) && !g_huCaughtUp.count(s.npc)) { g_huMissing = s.npc; g_huMissingAt = g_clock; }
                // Arcade Bloater's helpers: made here now, not at the next 2 s list. With none alive here the boss script would end the fight
                if (inNrEnc && !(s.flags & 1) && g_alive.have && coop::ArcadeReinforcementBase(s.npc) && !g_known.count(s.npc)
                    && !g_partnerPreKilled.count(s.npc) && !g_alive.enemies.count(s.npc) && !g_spawnTries.count(s.npc)) {
                    g_alive.enemies[s.npc] = { s.pos[0], s.pos[1], s.pos[2] };
                    g_nextReconcile = 0.0f;
                }
                continue;
            }
            Follower& f = g_followers[s.npc];
            const bool wantClientOwn = coop::ShouldClientOwnEnemy(false, inNrEnc, false, s.flags) && !IsDeadOrZeroHp(s.npc);
            const bool wasClientOwn = g_clientOwnedLocal.count(s.npc) != 0;
            if (!(s.flags & 1)) f.hostArmed = (s.flags & 2) != 0;   // dead there: ours falls with its weapon as it is
            f.hostAlert = coop::HostAlertFromFlags(s.flags);
            f.hostStunned = (s.flags & coop::kEnemyFlagHostStunned) != 0;
            f.clientOwned = wantClientOwn;
            const float prevSeen = f.lastSeen;
            f.lastSeen = g_clock;
            if (g_hostClaimed.insert(s.npc).second) f.claimedAt = g_clock;   // H4
            if (s.flags & 1) { if (f.hostDeadSince < 0.0f) f.hostDeadSince = g_clock; }
            else f.hostDeadSince = -1.0f;
            if (BossIgcHolds(s.npc)) continue;             // no authority change or target write while our boss cinematic plays on it

            if (wantClientOwn && !wasClientOwn) {
                bool placed = false;
                float takeYaw = 0.0f;
                {   // our copy stands where the host's enemy is before its AI starts here. A first host state that already says
                    // client-owned skipped TickFollowers' first-position snap (f.snapped is set below): CAPTURE 18:27:28, 7 wave copies
                    // taken ~60 m from the host's (x -10 there, +50 here) -> the host's followers jumped onto ours and all 7 swapped back and
                    // forth every 2 s; a lagging (gliding) follower likewise handed its error to the host.
                    constexpr float kTakeSnapDist = 2.0f;
                    const float hp[3] = { s.pos[0], s.pos[1], s.pos[2] };
                    const Transform tc = LOCATOR::GET_TRANSFORM(s.npc);
                    const float cur[3] = { tc.Position.x, tc.Position.y, tc.Position.z };
                    const float err = Dist3(cur, hp);
                    // teleport on EVERY take (near: where the copy stands, no visible move). A streamed copy is placed with
                    // set-object-locator (exe+D5B8C0: bound frame only) under the root-locator guard; only npc-teleport-to (exe+1D58840 ->
                    // exe+1D8A760 -> exe+1D7F4D0) moves the engine's nav / move state to the locator. Without it the AI restarted from the
                    // copy's last teleport / spawn point: host 6 pops of 6-13 m 0.2-0.6 s after a hand-off, none after a teleported take.
                    const bool distant = err > kTakeSnapDist;
                    const Vector3 target = distant ? Vector3{ hp[0], hp[1], hp[2] } : tc.Position;
                    const Quaternion rot = YawQuat(distant ? s.yaw : YawOf(tc.Rotation));
                    takeYaw = YawOf(rot);
                    if ((placed = TeleportOnTake(s.npc, distant))) {
                        net::hooks::PuppetTeleportScope allow;   // ours, never blocked by a guard
                        DC::Call<"npc-teleport-to">(s.npc, MEMORY::ALLOC_BOUND_FRAME(target, rot));
                    }
                    LOCATOR::SET_OBJECT_LOCATOR(s.npc, MEMORY::ALLOC_BOUND_FRAME(target, rot));
                    if (distant) {
                        static int s_takeSnapLogs = 0;
                        if (++s_takeSnapLogs <= 30 || s_takeSnapLogs % 100 == 0)
                            TO1_LOG("[enemy-ai] %016llX was %.1f m from where the host had it: moved there\n", static_cast<unsigned long long>(s.npc), err);
                    }
                }
                // host delegated AI authority to us -- release script mode, blind/deaf, guard & combat-pose
                g_clientOwnedLocal.insert(s.npc);
                StatusRoleChanged(s.npc);
                f.clientTakeAt = g_clock;
                g_enemyIdsStale = true;
                g_csNextPick = 0.0f;                       // stream it from the next frame, not up to 0.5 s later
                if (const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(s.npc)))
                    ClearGuardedEnemy(o, EnemyProcessId(o));
                ClearMuteGrenade(static_cast<uintptr_t>(DcManager::LookupObject(s.npc)));   // its AI runs here now
                DropCombatPoseCaches(s.npc, true);
                f.aiOff = false;
                f.hostWeapon = f.givenWeapon = 0;          // the weapon of the turn before
                f.snapped = true;
                UnhideUnclaimed(s.npc, "it runs on this PC");
                g_unclaimedDone.insert(s.npc);
                const int64_t ownAware = static_cast<int64_t>(DC::Call<"npc-get-awareness">(s.npc, SID("player")));   // missing native = -1
                const uint8_t wake = coop::aggro::TakeAware(f.hostAlert, ownAware);
                if (!RunOnStart(s.npc, f, takeYaw, wake, placed ? nullptr : "it fights here")) ReleaseTakeOver(s.npc, wake);
                PublishFollowerPtrs();                     // immediately allow real native bullet/melee damage
                PublishGuardedEnemies();
                if (++g_authLogs <= 60 || g_authLogs % 50 == 0)
                    TO1_LOG("[enemy-ai] %016llX runs on this PC now (wake %u: the host's alert %u, its own of our player %lld)\n", static_cast<unsigned long long>(s.npc),
                        static_cast<unsigned>(wake), static_cast<unsigned>(f.hostAlert), static_cast<long long>(ownAware));
                continue;
            }
            if (!wantClientOwn && wasClientOwn) {
                // host reclaimed AI authority -- stop streaming our pose & return to follower mode
                // it died here: its death stream starts before the channel goes (session::Update runs before Tick)
                if (IsDead(s.npc)) StartDeathStream(s.npc, "our enemy died");
                if (IsDeadOrZeroHp(s.npc)) g_ownedDeadLocal.insert(s.npc);   // its last throw is still ours to send
                g_clientOwnedLocal.erase(s.npc);
                StatusRoleChanged(s.npc);
                g_enemyIdsStale = true;
                DropCombatPoseCaches(s.npc);
                f.aiOff = false;
                f.snapped = true;                          // already at the real world position, no snap pop
                if (++g_authLogs <= 60 || g_authLogs % 50 == 0)
                    TO1_LOG("[enemy-ai] %016llX runs on the host again\n", static_cast<unsigned long long>(s.npc));
            }
            if (wantClientOwn) continue;                   // our local AI owns its transform while active

            // just handed back: targetPos is from before our AI had it (seconds and metres old). Its "pace" over one
            // packet interval (8.75 m / 33 ms = 265 m/s) made TickFollowers pop the copy instead of gliding it.
            if (wasClientOwn) f.hostSpeed = 0.0f;
            else if (f.haveTarget) {                       // the host enemy's pace, from its last two positions
                const float age = g_clock - prevSeen;
                if (age > 0.02f && age < 1.0f) {
                    const float dx = s.pos[0] - f.targetPos[0], dz = s.pos[2] - f.targetPos[2];
                    const float v = std::sqrt(dx * dx + dz * dz) / age;
                    f.hostSpeed = f.hostSpeed * 0.5f + v * 0.5f;
                }
            }
            SetFollowTarget(f, s.pos, wasClientOwn);
            f.targetYaw = s.yaw;
            f.haveTarget = true;
        }
    }

    bool IsPuppet(StringId64 npc) { return IsPuppetImpl(npc); }

    void NotePartnerShot(uint8_t senderSlot)
    {
        if (senderSlot < kMaxNetPlayers) g_lastPartnerShot[senderSlot] = { net::session::ConnectionGeneration(), g_clock };
    }

    void NoteLocalBulletHit(const LocalBulletHitCapture& hit)
    {
        if (!hit.victimPid) return;
        std::lock_guard<std::mutex> lk(g_localHitsLock);
        if (g_localHits.size() < 32) g_localHits.push_back(hit);
    }

    void NoteLocalThrowHit(uint32_t victimPid)
    {
        g_ourThrowHit.store(static_cast<uint64_t>(victimPid) << 32 | static_cast<uint32_t>(GetTickCount64()), std::memory_order_relaxed);
    }

    // from the projectile hooks (any thread). Fixed queue, no allocation.
    void NoteEnemyThrow(const EnemyThrowCapture& c)
    {
        if (g_inThrowReplay || !c.pid) return;
        std::lock_guard<std::mutex> lk(g_throwLock);
        if (g_throwQueueN < kThrowQueue) g_throwQueue[g_throwQueueN++] = c;
    }

    bool MuteCopyGrenade(uintptr_t thrower)            // from hk_EmitGrenade (any thread)
    {
        if (g_inThrowReplay || !thrower || !GrenadeMutedPid(EnemyProcessId(thrower))) return false;
        g_mutedGrenades.fetch_add(1, std::memory_order_relaxed);
        return true;
    }

    void MuteCopyDeathBurst(uintptr_t inf)             // from hk_InfBurstDeath (any thread)
    {
        // our kill of a copy whose AI runs on the other PC: that PC's burst is the real one and is relayed
        if (inf && GrenadeMutedPid(EnemyProcessId(inf))) RememberHarmlessCopy(inf);
    }

    void OnHunted(uint8_t senderSlot, const uint8_t* data, uint8_t size)   // client; applied by TickHuntedClient
    {
        size_t sz = size;
        if (senderSlot != 0 || net::session::IsHost() || !g_encEpoch || size < sizeof(CoopHuntedEvent) || !EpochOk(data, sz, __func__)) return;
        RefreshClockRoute();
        CoopHuntedEvent e{};
        std::memcpy(reinterpret_cast<uint8_t*>(&e) + sizeof(uint32_t), data, sizeof(CoopHuntedEvent) - sizeof(uint32_t));
        const int previous = g_huRx.encEpoch == g_encEpoch ? g_huRx.secsLeft : 0;
        if (!coop::wavecopy::AcceptHuntedSeconds((e.flags & 1) != 0, e.secsLeft, previous)) return;
        e.encEpoch = g_encEpoch;
        g_huRx = e;
        g_huRxAt = g_clock;
    }

    void OnSlowTime(uint8_t senderSlot, const uint8_t* data, uint8_t size)   // either way
    {
        if (senderSlot >= kMaxNetPlayers || size < sizeof(CoopSlowTimeEvent)) return;
        CoopSlowTimeEvent e{};
        std::memcpy(&e, data, sizeof(e));
        if (!g_encEpoch || e.encEpoch != g_encEpoch) return;
        RefreshClockRoute();
        if (g_stRxAny && static_cast<int16_t>(static_cast<uint16_t>(e.seq - g_stRxSeq)) <= 0) return;   // a late resend (events are not ordered)
        g_stRxAny = true;
        g_stRxSeq = e.seq;
        float secs = 0.0f;
        bool on = false;
        if (!SlowTimeRead(secs, on)) {
            if (++g_stLogs <= 400) TO1_LOG("[slowtime] partner slowed time (%.2f s) but our slow-time modifier is not running (encounter %u)\n", e.secsLeft, g_encEpoch);
            return;
        }
        if (!coop::SlowTimeShouldApply(e.secsLeft, on, secs)) return;
        DC::Call<"set-float">(kStTimer, e.secsLeft, kStEnt);
        DC::Call<"set-boolean">(kStOn, 1ull, kStEnt);
        g_stPrev = e.secsLeft;                             // our own write is not a new local edge (no echo)
        g_stPrevOn = true;
        if (++g_stLogs <= 400) TO1_LOG("[slowtime] partner's headshot -> our time slowed too (%.2f s, ours was %s %.2f) encounter %u\n", e.secsLeft, on ? "on" : "off", secs, g_encEpoch);
    }

    void OnTimeLimit(uint8_t senderSlot, const uint8_t* data, uint8_t size)  // client; applied by TickTimeLimitClient
    {
        if (senderSlot != 0 || net::session::IsHost() || !g_encEpoch || size < sizeof(CoopTimeLimitEvent)) return;
        CoopTimeLimitEvent e{};
        std::memcpy(&e, data, sizeof(e));
        if (e.encEpoch != g_encEpoch || !std::isfinite(e.secsLeft) || e.secsLeft < 0.f || e.secsLeft > 3600.f) return;
        RefreshClockRoute();
        // the host's timer only counts down within an encounter (a wave pause keeps it): a late resent higher one is stale
        if (g_tlRx.encEpoch == g_encEpoch && g_tlRx.secsLeft > 0.0f && e.secsLeft > g_tlRx.secsLeft + 0.5f && g_clock - g_tlRxAt < 1.5f) return;
        g_tlRx = e;
        g_tlRxAt = g_clock;
    }

    void OnWaveClock(uint8_t senderSlot, const uint8_t* data, uint8_t size)   // client; applied by TickWaveClockClient
    {
        size_t sz = size;
        if (net::session::IsHost() && senderSlot != 0) {   // the client's bench / menu / escape (applied by TickWaveClockHost)
            if (!g_encEpoch || size < sizeof(CoopWaveClockEvent) || !EpochOk(data, sz, __func__)) return;
            RefreshClockRoute();
            CoopWaveClockEvent p{};
            std::memcpy(reinterpret_cast<uint8_t*>(&p) + sizeof(uint32_t), data, sizeof(CoopWaveClockEvent) - sizeof(uint32_t));
            if (p.mode == kWcLightning || (g_wcPeerAt > -50.0f && !coop::WaveClockSeqNewer(p.seq, g_wcPeerSeq))) return;   // late resent: stale
            g_wcPeerSeq = p.seq; g_wcPeerMode = p.mode; g_wcPeerPhase = p.phase; g_wcPeerWant = (p.flags & kWcFlagWant) != 0; g_wcPeerAt = g_clock;
            return;
        }
        if (senderSlot != 0 || net::session::IsHost() || !g_encEpoch || size < sizeof(CoopWaveClockEvent) || !EpochOk(data, sz, __func__)) return;
        RefreshClockRoute();
        CoopWaveClockEvent e{};
        std::memcpy(reinterpret_cast<uint8_t*>(&e) + sizeof(uint32_t), data, sizeof(CoopWaveClockEvent) - sizeof(uint32_t));
        if (e.mode == kWcLightning) {                      // the host's arcade lightning (applied by TickLightning)
            const bool known = g_clock - g_lfRxAt < 30.0f;
            if (known && e.wave != g_lfRxSeq && !coop::WaveClockSeqNewer(e.wave, g_lfRxSeq)) return;   // late resent: older
            if (known && e.wave != g_lfRxSeq) g_lfRxNew = true;
            g_lfRxSeq = e.wave;
            g_lfRxAt = g_clock;
            return;
        }
        if (g_wcRx.encEpoch == g_encEpoch && !coop::WaveClockSeqNewer(e.seq, g_wcRx.seq)) return;   // a late resent one is stale
        e.encEpoch = g_encEpoch;
        g_wcRx = e;
        g_wcRxAt = g_clock;
    }

    bool IsThrowReplayAttacker(uintptr_t attacker)
    {
        if (!attacker) return false;
        const uint32_t pid = EnemyProcessId(attacker);
        if (!pid) return false;
        const uint64_t now = GetTickCount64();
        for (int i = 0; i < kThrowReplayPids; ++i)
            if (g_throwReplayPid[i].load(std::memory_order_relaxed) == pid && g_throwReplayUntil[i].load(std::memory_order_relaxed) > now)
                return true;
        return false;
    }

    // NEVT_COOP_ENEMY_THROW. The same item leaves our copy of the thrower with the owner's spawn point and
    // velocity, so the projectile, its flight, landing, explosion / fire / gas and sounds all run natively here. Its damage
    // does not: the copy is remembered for 20 s and net-hooks drops its explosion / gas / fire attacks (kinds 2/3/4), because
    // the owner's real projectile already hurts our player's puppet there and that damage is relayed (OnPuppetDamaged).
    void OnEnemyThrow(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        (void)senderSlot;
        if (!g_encEpoch || size < sizeof(CoopEnemyThrowEvent)) return;
        CoopEnemyThrowEvent e{};
        memcpy(&e, data, sizeof(e));
        size_t sz = size;
        if (!EpochOk(data, sz, __func__)) return;
        const bool isHost = net::session::IsHost();
        if (!e.npc || IsPuppet(e.npc) || (e.kind != kInfBurstAttack && !coop::EnemyThrowMoving(e.item, e.vel)) || !CoopEnemyThrowSanitize(e)) return;
        // no ownerless fallback: a projectile without an owner could not be told apart from the world's own damage
        const uintptr_t copy = static_cast<uintptr_t>(DcManager::LookupObject(e.npc));
        const uint32_t pid = copy ? EnemyProcessId(copy) : 0;
        // only the AI owner's throws. a delegated enemy that just died has left g_clientOwnedHost / g_clientOwnedLocal,
        // its death bomb still counts (host: its copy is still in the grenade mute list; client: g_ownedDeadLocal)
        if (isHost ? (g_clientOwnedHost.count(e.npc) == 0 && !GrenadeMutedPid(pid)) : (g_clientOwnedLocal.count(e.npc) != 0 || g_ownedDeadLocal.count(e.npc) != 0)) return;
        if (!pid) {
            if (++g_throwRxLogs <= 400) TO1_LOG("[enemies] a throw of %016llX is not shown: it is not here\n", static_cast<unsigned long long>(e.npc));
            return;
        }
        // remembered BEFORE the throw: an impact can land in the same frame (shared helper)
        // shortcut: an enemy whose AI moves to this PC within 20 s keeps its explosions harmless here until then; clear on TakeOver if seen
        RememberHarmlessCopy(copy, e.kind == kInfBurstAttack ? 2000 : 20000);   // a living shambler that comes over soon must be able to hurt again
        if (e.kind == kInfBurstAttack || e.kind == kInfBurstDeath) {   // the engine's own Infected event on our copy
            const bool infected = IsOfClass(copy, kRvaInfectedClassId);
            const bool done = e.kind == kInfBurstDeath && (Rd<uint8_t>(copy + 0x8AF1) & 0x10) != 0;   // Infected_ExplodeDeath sets it
            if (infected && !done) {
                g_inThrowReplay = true;
                DC::Call<"send-event">(e.kind, e.npc);
                g_inThrowReplay = false;
            }
            return;
        }
        using ThrowCoreFn = uintptr_t(__fastcall*)(const float*, const float*, uint64_t, uint64_t, float, uintptr_t);
        using PhysFn = uintptr_t(__fastcall*)(uint64_t);
        using VelFn = void(__fastcall*)(uintptr_t, float*);
        alignas(16) float from[4] = { e.from[0], e.from[1], e.from[2], 1.0f };
        alignas(16) float to[4] = { e.to[0], e.to[1], e.to[2], 1.0f };
        alignas(16) float vel[4] = { e.vel[0], e.vel[1], e.vel[2], 0.0f };
        if (!net::engine::ThrowableKnownHere(e.item)) {   // unknown bullet def = AV exe+1357759 in EmitThrown exe+11B6ED0
            if (++g_throwRxLogs <= 400) TO1_LOG("[enemies] a throw of %016llX is not shown: item %016llX is not loaded here\n", static_cast<unsigned long long>(e.npc), static_cast<unsigned long long>(e.item));
            return;
        }
        g_inThrowReplay = true;
        const uintptr_t proc = GameFn<ThrowCoreFn>(0x654CD0)(from, to, e.item, e.kind, -1.0f, copy);   // returns the projectile (0 = unknown item)
        g_inThrowReplay = false;
        if (proc) {
            if (const uintptr_t phys = GameFn<PhysFn>(0x11C7070)(proc))   // the owner's exact launch, as NEVT_THROWPROJECTILE does
                GameFn<VelFn>(0x11C8B00)(phys, vel);
            if (e.kind == kProjKindPustule) DropHeldSac(copy);
        }
        if (!proc && ++g_throwRxLogs <= 400)
            TO1_LOG("[enemies] a throw of %016llX could not be shown (item %016llX)\n", static_cast<unsigned long long>(e.npc), static_cast<unsigned long long>(e.item));
    }

    void OnBuddyEvent(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        (void)senderSlot;
        if (size < sizeof(CoopBuddyEvent)) return;
        CoopBuddyEvent evt{};
        memcpy(&evt, data, sizeof(evt));
        const bool alive = (evt.flags & coop::kBuddyFlagAlive) != 0 && evt.buddySid != 0;
        const bool changed = (evt.buddySid != g_remoteBuddySenderSid) || (evt.lookSid != g_remoteBuddyLook) || (alive != g_remoteBuddyAlive);
        if (evt.buddySid != g_remoteBuddySenderSid || evt.lookSid != g_remoteBuddyLook) {
            if (g_remoteBuddyCopySid) DespawnRemoteBuddy("companion changed");
            g_remoteBuddyLookStartMs = 0;
            g_remoteBuddySpawnNext = 0.0f;
            g_remoteBuddyHavePos = false;
        }
        g_remoteBuddySenderSid = evt.buddySid;
        g_remoteBuddyRxAt = g_clock;
        g_remoteBuddyLook = evt.lookSid;
        if (evt.weaponSid != g_remoteBuddyWeapon) { g_remoteBuddyWpnNext = 0.0f; g_remoteBuddyWpnWait = 1.0f; }   // the waits belong to the old one
        g_remoteBuddyWeapon = evt.weaponSid;
        g_remoteBuddyFlags = evt.flags;
        g_remoteBuddyAlive = alive;
        if (changed) {
            TO1_LOG("[companion] the partner's is %s (%016llX, look %016llX)\n", alive ? "here" : "gone", static_cast<unsigned long long>(evt.buddySid), static_cast<unsigned long long>(evt.lookSid));
        }
    }

    // either way (FoeSide). Host: kCoopFoeGiveBack -- an enemy it delegated fights our side's copy on the client: taken back,
    // held here and pointed at our real companion / made aware of our player. Client: kCoopFoeTakeIt -- applied by TickFoeClient.
    void OnBuddyFoe(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        (void)senderSlot;
        size_t sz = size;
        if (!g_encEpoch || size < sizeof(CoopBuddyFoeEvent) || !EpochOk(data, sz, __func__)) return;
        CoopBuddyFoeEvent e{};
        std::memcpy(reinterpret_cast<uint8_t*>(&e) + sizeof(uint32_t), data, sizeof(CoopBuddyFoeEvent) - sizeof(uint32_t));
        if (!e.npc || IsPuppet(e.npc) || !ENTITY::DOES_EXIST(e.npc) || IsDeadOrZeroHp(e.npc)) return;
        if (!net::session::IsHost()) {
            if (e.kind == kCoopFoeTakeIt) g_foeRx[e.npc] = FoeRx{ g_clock + coop::aggro::kFoeHoldSec, false };
            return;
        }
        if (e.kind != kCoopFoeGiveBack || g_clientOwnedHost.count(e.npc) == 0 || g_clock < g_weIgnoredTill) return;   // we are down: it stays there
        AggroState& st = g_aggro[e.npc];
        st.target = coop::aggro::AggroTarget::NativeHost;
        st.lastSwapAt = g_clock;
        st.foeSide = -1;
        st.foeUntil = st.noDelegateUntil = g_clock + coop::aggro::kFoeHoldSec;
        ReclaimFromClient(e.npc, "it fights our side's copy on the partner's PC", true);
        const StringId64 lb = (g_localBuddySid && ENTITY::DOES_EXIST(g_localBuddySid) && !IsDead(g_localBuddySid)) ? g_localBuddySid : 0;
        const bool toBuddy = e.who == kCoopFoeCompanion && lb;
        FightHere(e.npc, toBuddy ? lb : SID("player"), toBuddy);
        if (toBuddy) st.foeForced = true;
        static int s_logs = 0;
        if (++s_logs <= 400) TO1_LOG("[enemy-ai] %016llX came back from the client: it fought our %s\n", static_cast<unsigned long long>(e.npc), toBuddy ? "companion" : "player");
    }

    StringId64 LocalBuddy() { return g_localBuddySid; }
    StringId64 RemoteBuddyCopy() { return g_remoteBuddyCopySid; }

    bool IsRemoteBuddyCopyPtr(uintptr_t npc) { return g_rbCopy.Matches(npc); }

    void NoteRemoteBuddyCopyAttack(uint32_t attackerPid, uint8_t attackKind, uint64_t weaponSid)   // engine thread
    {
        g_rbAtkPid.store(attackerPid, std::memory_order_relaxed);
        g_rbAtkKind.store(attackKind, std::memory_order_relaxed);
        g_rbAtkWeapon.store(weaponSid, std::memory_order_relaxed);
        g_rbAtkAt.store(GetTickCount64(), std::memory_order_relaxed);
    }

    // health damage on our copy of the partner's companion (hk_CoopHealthApplyDamage, engine thread, same rules as
    // OnPuppetDamaged). The copy takes none here; a hit by an enemy whose AI runs HERE (EnemyByProcessId: host-owned on the host,
    // client-owned on the client) goes to the partner (OnBuddyHurt). Copies of the partner's enemies fire harmless replays
    // (hk_CoopBulletHit) and our own player's hits are zeroed in the AttackDispatch hook, so neither is sent.
    bool OnRemoteBuddyCopyDamaged(uintptr_t healthComp, float amount)
    {
        const StringId64 sid = g_rbSid.load(std::memory_order_relaxed);
        const uintptr_t copy = sid ? static_cast<uintptr_t>(DcManager::LookupObject(sid)) : 0;   // where it is now, as PuppetOwningHealth does
        if (!healthComp || !copy || Rd<uintptr_t>(copy + 0x610) != healthComp) return false;
        if (!(amount >= 1.0f) || amount >= 500.0f) return true;                         // burn ticks / death zones (OnPuppetDamaged)
        if (GetTickCount64() - g_rbAtkAt.load(std::memory_order_relaxed) > 300) return true;   // no attack on it just now
        const StringId64 atk = EnemyByProcessId(g_rbAtkPid.load(std::memory_order_relaxed));
        const uint32_t epoch = g_rbEpoch.load(std::memory_order_relaxed);
        if (!atk || !epoch) return true;
        CoopBuddyHurtEvent e{};
        e.encEpoch = epoch;
        e.attacker = atk;
        e.weapon = g_rbAtkWeapon.load(std::memory_order_relaxed);
        e.damage = amount;
        e.attackKind = g_rbAtkKind.load(std::memory_order_relaxed);
        net::session::SendEvent(NEVT_COOP_BUDDY_HURT, e);                                // the event ring is thread safe
        return true;
    }

    void OnEnemyHit(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        if (size < sizeof(CoopEnemyHitEvent)) return;
        CoopEnemyHitEvent evt{};
        memcpy(&evt, data, sizeof(evt));
        if (!evt.npc || IsPuppet(evt.npc) || !ENTITY::DOES_EXIST(evt.npc) || IsDeadOrZeroHp(evt.npc)) return;
        if (BossIgcHolds(evt.npc)) return;                 // our own boss cinematic plays on it; a replayed hit could cut it
        // apply detailed hit-zone reaction only on whichever peer currently owns this enemy's AI
        if (net::session::IsHost()) {
            if (g_clientOwnedHost.count(evt.npc) != 0) return;
            g_aggro[evt.npc].lastPartnerHitAt = g_clock;       // hit-threat pull
        } else {
            if (g_clientOwnedLocal.count(evt.npc) == 0) return;
        }
        if (g_lastBulletReact.size() >= 512 && !g_lastBulletReact.count(evt.npc)) g_lastBulletReact.clear();
        g_lastBulletReact[evt.npc] = g_clock;              // suppress duplicate generic bullet react on NEVT_COOP_ENEMY
        // never inject an Attack into an enemy in a melee / grab with our player (see ApplyHitWithReaction);
        // NEVT_COOP_ENEMY still sets its health
        if (DC::Call<"npc-in-melee-with-player?">(evt.npc) == 1) return;

        const uintptr_t target = static_cast<uintptr_t>(DcManager::LookupObject(evt.npc));
        const uintptr_t player = static_cast<uintptr_t>(DcManager::LookupObject(SID("player")));
        if (!target || !player) return;
        if (MeleeOnlyBrute(evt.npc)) { DC::Call<"npc-flinch">(evt.npc); RevealInvisibleCopy(evt.npc); return; }

        const float local = EnemyHealth(evt.npc);
        if (!(local > 1.0f) || !std::isfinite(local)) return;
        const float reactDmg = coop::ReactionHitDamage(evt.damage);
        uint64_t weapon = evt.weapon ? evt.weapon : net::engine::GetPlayerWeaponId(player);
        if (!weapon) weapon = SID("pistol-beretta");
        uintptr_t attacker = PuppetOf(senderSlot);
        if (!attacker) attacker = player;

        net::engine::DetailedHitParams hp{};
        for (int k = 0; k < 3; ++k) {
            hp.relPos[k] = std::isfinite(evt.relPos[k]) ? (std::max)(-3.0f, (std::min)(3.0f, evt.relPos[k])) : 0.0f;
            hp.hitDir[k] = SaneNumber(evt.hitDir[k]) ? evt.hitDir[k] : 0.0f;
        }
        hp.hitPart = evt.hitPart;
        hp.entry40 = evt.entry40;
        hp.hitJointIdx = evt.hitJointIdx;
        hp.hasHitJoint = evt.hasHitJoint;
        hp.hitFlags9B4 = evt.hitFlags9B4;
        hp.hitFlags9B5 = evt.hitFlags9B5;
        hp.hasHitRecord = (evt.hitFlags & kCoopHitRecord) != 0;
        hp.pellets = (evt.hitFlags & kCoopHitPellets) != 0;

        const bool cleared = ClearFlinchOfSameShot(target);
        const RatKingReplay noShare(evt.npc);
        net::hooks::AllowReplayDamage(true, target);
        net::engine::FireAttackDetailed(target, player, attacker, weapon, reactDmg, hp);
        const bool reacted = EnemyHealth(evt.npc) < local - 0.01f;
        if (!reacted) net::engine::FireAttackEx(target, player, attacker, weapon, reactDmg, 0);
        net::hooks::AllowReplayDamage(false);
        static int s_hitLogs = 0;
        if (++s_hitLogs <= 600) {
            LastReaction r;
            const bool started = ReadLastReaction(target, r) && r.at == r.now;
            TO1_LOG("[hit] partner's shot on %016llX: %.0f damage %.1f m up, health %.0f%s%s -> %s (row %016llX%s)\n", static_cast<unsigned long long>(evt.npc),
                evt.damage, evt.relPos[1], local, hp.pellets ? ", shotgun" : "", (evt.hitFlags9B5 & 8) ? ", stuns" : "",
                !started ? "no reaction" : r.layer ? "flinch" : "full reaction", static_cast<unsigned long long>(r.id), cleared ? ", its copy's flinch cleared" : "");
        }

        // Keep NEVT_COOP_ENEMY as sole exact-HP authority so we never double-subtract or echo damage back
        if (!IsDead(evt.npc)) ENTITY::SET_HEALTH(evt.npc, local);
    }

    void OnEnemyAnim(uint8_t senderSlot, const uint8_t* data, size_t size)
    {
        if (size < kCoopEnemyAnimHeader) return;
        static CoopEnemyAnimPayload pkt;
        memcpy(&pkt, data, (std::min)(size, sizeof(pkt)));
        const size_t need = kCoopEnemyAnimHeader + (pkt.bits + 7u) / 8u;
        if (!pkt.npc || !pkt.bits || size < need) return;
        if (!ENTITY::DOES_EXIST(pkt.npc) || IsDead(pkt.npc) || IsPuppet(pkt.npc)) return;
        if (pkt.npc != g_rxAnimNpc) {
            StopRxEnemyAnim();
            NetAnimClearSlot(kRxAnimSlot);                 // fresh sequence baseline / banks
            g_rxAnimNpc = pkt.npc;
            g_rxHavePlace = false;
        }
        g_rxAnimLast = g_clock;
        if (coop::CombatPoseHasValidTransform(pkt.pos, pkt.rot)) {
            memcpy(g_rxPos, pkt.pos, sizeof g_rxPos);
            memcpy(g_rxRot, pkt.rot, sizeof g_rxRot);
            g_rxHavePlace = true;
        }
        if (!NetSetSlotOwnRig(kRxAnimSlot, pkt.npc)) return;   // rig learned next frame
        if (NetAnimRxIngest(kRxAnimSlot, pkt.seq)) {
            NetSetRemoteAnimCmds(kRxAnimSlot, pkt.data, pkt.bits, pkt.skelId, 0, pkt.sendMs);
        }
        NetApplyRemoteAnim(kRxAnimSlot, pkt.npc, pkt.spine);
        NetSetSlotStreamAlive(kRxAnimSlot, true);
    }

    void OnEvent(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        size_t sz = size;
        if (!EpochOk(data, sz, __func__)) return;
        if (!g_encEpoch && coop::InNoReturn()) return;
        RefreshClockRoute();                               // packets come in while Tick stands still (pause)
        if (sz % sizeof(CoopEnemyEntry) || sz > kCoopEnemyPerEvent * sizeof(CoopEnemyEntry)) return;
        const size_t n = sz / sizeof(CoopEnemyEntry);
        for (size_t i = 0; i < n; ++i) {
            CoopEnemyEntry e;
            memcpy(&e, data + i * sizeof(CoopEnemyEntry), sizeof(e));
            const bool share = e.dead == 2;                // the stalker's share of a hit on the Rat King
            if (share) e.dead = 0;
            if (!coop::hurtguard::ValidEnemySample(e.npc, e.health, e.dead)) continue;
            const bool existsHere = ENTITY::DOES_EXIST(e.npc);
            if (coop::ShouldRecordPreSpawnKill(net::session::IsHost(), coop::InNoReturn(), coop::InNoReturnHub(), e.dead != 0,
                                               existsHere, IsPuppet(e.npc))
                && g_partnerPreKilled.size() < kMaxPreKilled)
                g_partnerPreKilled.try_emplace(e.npc, g_clock);
            if (IsPuppet(e.npc) || !existsHere) continue;

            Known& k = g_known[e.npc];
            if (IsDead(e.npc)) {
                if (e.dead && !k.dead) TO1_LOG("[enemies] the partner killed %016llX (its hit killed it here too)\n", static_cast<unsigned long long>(e.npc));
                if (e.dead) k.dead = true;   // A late nonlethal hit cannot acknowledge our pending kill.
                continue;
            }

            if (e.dead) {
                k.dead = true;                             // recorded first: our own Tick must not echo it
                k.health = 0.0f;
                if (DeferBossDeath(e.npc)) continue;       // the Rat King dies in our own death cinematic
                ApplyDeath(e.npc, PuppetOf(senderSlot));   // the death reaction faces the killer
                continue;
            }
            if (BossIgcHolds(e.npc)) continue;             // our own boss cinematic plays on it; a replayed hit could cut it
            const float local = EnemyHealth(e.npc);
            float target = 0.f;
            if (k.dead || !k.damage.Merge(e.damageTotal, e.health, local, target)) continue;
            // Network receive runs before TickDamage. Preserve a local shot since the previous sample,
            // including the case where the combined shots killed the enemy.
            const bool script = ScriptTookHealth(e.npc, k);
            if (!(script && e.npc == kBossRk) && k.damage.Capture(k.health, local)) {
                std::vector<CoopEnemyEntry> pending{ { e.npc, local, static_cast<uint8_t>(script ? 2 : 0), k.damage.sent } };
                FlushDamage(pending);
                if (net::session::IsHost()) g_hostHitAt[e.npc] = g_clock;
            }
            k.health = local;
            if (target <= 0.f) {
                // Neither player had a lethal hit alone. Publish one reliable death for convergence.
                SendKillNow(e.npc, "the damage of both players together");
                if (!DeferBossDeath(e.npc)) ApplyDeath(e.npc, PuppetOf(senderSlot));
                continue;
            }
            e.health = target;
            const float pct = share ? floatFromUint64(DC::Call<"get-object-health-percentage">(e.npc)) : 0.0f;
            if (pct > 0.0f && pct <= 1.0f && coop::hurtguard::ApplyPartnerHit(k.dead, local, e.health)) {   // as the script does it: the bar stays
                DC::Call<"set-health-parameters">(e.npc, 0.0f, 0.0f, static_cast<uint64_t>(target / pct), static_cast<uint64_t>(target));
                const float now = EnemyHealth(e.npc);
                k.health = std::isfinite(now) ? (std::min)(local, now) : target;
                ScriptTookHealth(e.npc, k);                // the new maximum
            }
            else if (coop::hurtguard::ApplyPartnerHit(k.dead, local, e.health)) {
                if (net::session::IsHost()) g_aggro[e.npc].lastPartnerHitAt = g_clock;   // hit-threat pull
                const bool shot = senderSlot < kMaxNetPlayers && g_lastPartnerShot[senderSlot].Recent(net::session::ConnectionGeneration(), g_clock, kShotWindow);
                const auto lr = g_lastBulletReact.find(e.npc);
                if (shot && coop::ShouldBulletReact(net::session::IsHost(), IsScriptModeFollower(e.npc), g_clock,
                                                    lr != g_lastBulletReact.end() ? lr->second : -1.0f, kBulletReactCooldown)) {
                    if (g_lastBulletReact.size() >= 512 && lr == g_lastBulletReact.end()) g_lastBulletReact.clear();   // bound: a wave is far smaller
                    g_lastBulletReact[e.npc] = g_clock;    // bullet hit reaction, then the exact health
                    ApplyHitWithReaction(e.npc, e.health, PuppetOf(senderSlot), 0);
                }
                else if (shot) {
                    ENTITY::SET_HEALTH(e.npc, e.health);
                    RevealInvisibleCopy(e.npc);            // health only = no damage event for the invisible-enemies modifier
                }
                // the first flame burst at 01:41:51 preceded the burn flag by ~725 ms.
                else if (k.smallHits.HealthOnly(g_clock, local - e.health, RxBurning(e.npc), coop::PartnerFlameRecent(senderSlot)))
                    ENTITY::SET_HEALTH(e.npc, e.health);
                else {
                    // a swing outside the pair stream: the engine plays nothing for our replayed melee kind (exe+48B4E0), so bullet first
                    const bool swing = OwnedHere(e.npc) && e.npc != g_rvNpc && senderSlot < kMaxNetPlayers
                        && NetPlayers::BySlot(senderSlot).State().inMelee == 1;
                    ApplyHitWithReaction(e.npc, e.health, PuppetOf(senderSlot), swing ? 0 : 1);
                }
                const float applied = EnemyHealth(e.npc);
                // A failed readback still follows the write. Keeping the pre-hit
                // baseline here would echo that entire hit at the next sample.
                k.health = std::isfinite(applied) ? (std::min)(local, applied) : target;
            }
        }
    }
}
