// Modified for Psychies No Return Co-op by Psych since 2 December 2026. GPL-3.0; terms: NOTICE and, for Psych's changes, NOTICE-PSYCHIES.
#include "coop/worldsync.hpp"
#include "coop/effect-sync-logic.hpp"
#include "coop/lootsync.hpp"
#include "coop/lobbylink.hpp"   // SharedLoot
#include "coop/world-order.hpp"
#include "coop/coop.hpp"
#include "coop/enemysync.hpp"   // IsClientOwned (door opened by an enemy)
#include "coop/combat-pose-logic.hpp"   // SupplyDropPlan

#include "engine/script.hpp"
#include "net-protocol.hpp"
#include "net-session.hpp"
#include "net-player.hpp"
#include "net-common.hpp"       // g_base
#include "net-hooks.hpp"
#include "safe-mem.hpp"
#include "log.hpp"

#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstring>
#include <intrin.h>             // _ReturnAddress
#include <mutex>
#include <safetyhook.hpp>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace coop::world {

    namespace {
        float g_clock = 0.0f;

        bool ActiveEncounter()
        {
            return coop::InNoReturn() && !coop::InNoReturnHub() && enemies::EncounterEpoch() != 0;
        }

        // ---- doors ----------------------------------------------------------------------
        std::vector<DoorOpenEvent> g_doors;                // host: every door opened this session
        std::unordered_map<uint64_t, uint64_t> g_remoteDoors; // door sid -> when the sync opened it here

        // ---- partner: late-join list from the host ---------------------------------------
        std::vector<DoorOpenEvent> g_pendingDoors;
        std::vector<DoorOpenEvent> g_waitingDoors; // live events that arrived before the level object
        std::unordered_set<uint64_t> g_appliedDoors;
        bool g_wasPlaced = false;
        float g_nextLateSend = 0.0f;

        // ---- interactable object animations (drawers / cabinets / lockers / safes) --------------------
        // The opening of a drawer, cabinet, locker or safe is the object's own animate_ clip, played by its state
        // script (ss-openable-drawer / ss-openable-cabinet: animate_(drawer, "<scavenge anim>--drawer"), then
        // send-event 4806D1562A99B3FF -> OpenableObject::Open exe+88EEB0; ss-rogue-tumbler-safe 'open: animate_(self,
        // tag 56841CF021F117A7)). It ran only on the PC that used the object. Now: animate_ (exe+1879350, VM native,
        // rax = ret) on an object we were prompted for in the last 30 s is captured, its phase followed at 10 Hz and
        // sent; the other PC plays the same clip on its object of the same name (level objects share names) and holds
        // the last pose. The object's logic (loot inside) is NOT touched: with SHARED LOOT off the partner can still
        // search its own one.
        constexpr uintptr_t kRvaAnimateNative = 0x1879350;
        constexpr uint8_t kAnimateSig[11] = { 0x40, 0x53, 0x48, 0x83, 0xEC, 0x30, 0x4C, 0x89, 0x4C, 0x24, 0x20 };
        // Door update exe+358700 at the 'door-opened broadcast (exe+358BCA): rdi = the door, rbx = the opener's name.
        constexpr uintptr_t kRvaDoorOpenedSite = 0x358B93;
        constexpr uint8_t kDoorOpenedSig[7] = { 0x89, 0x75, 0xD3, 0x48, 0x89, 0x75, 0xC7 };
        SafetyHookInline g_hkAnimate;
        SafetyHookMid g_hkDoorOpened;
        thread_local bool t_ourAnimate = false;            // our own mirror call: not captured
        constexpr int kWatch = 4;
        std::atomic<uint64_t> g_watch[kWatch];             // interactables we were prompted for (main thread writes)
        float g_watchAt[kWatch] = {};
        struct AnimReq { uint64_t obj; uint64_t anim; };
        std::mutex g_reqLock;
        std::vector<AnimReq> g_animReq;                    // from the animate_ hook (any thread)
        std::vector<AnimReq> g_doorReq;                    // {door, opener} from the door-opened site (any thread)
        struct ObjTrack { uint64_t obj = 0, anim = 0; float started = 0.0f, lastSentPhase = -1.0f, lastPhase = -1.0f, stillSince = 0.0f; uint16_t seq = 0, revision = 0; };
        std::unordered_map<uint64_t, ClipOrder> g_received;
        std::vector<ObjTrack> g_tracks;                    // ours, being streamed
        uint16_t g_objSeq = 0;
        float g_nextObjPoll = 0.0f, g_nextWatch = 0.0f;
        struct ObjApplied { uint64_t anim = 0; uint16_t seq = 0; float at = 0.0f; };
        std::unordered_map<uint64_t, ObjApplied> g_objMirror;   // partner's objects animated here
        std::vector<CoopWorldObjAnim> g_objs;                   // host: last (final) state of every used object
        std::vector<CoopWorldObjAnim> g_pendingObjs;            // partner: the host's list
        std::unordered_set<uint64_t> g_appliedObjs;

        // chained infected. ss-proto-chained-infected runs on each release point ('chained-inf-center-pole-N, 86 in 33 No
        // Return layouts); pulling the pin, shooting it or grabbing the infected frees it only on that PC: the script sends its own
        // infected 'freed. The host runs that infected, so a guest's release did nothing, and after a host's the guest kept chain, prompt
        // and path blockers. A freed point goes over as a NEVT_COOP_WORLDOBJ final whose "clip" is the script state; there its own event
        // D4BE604F.. (sent between linked points) frees infected and point with the game's sound.
        constexpr uint64_t kPoleHeld = 0x504FAD43ADD39345ull, kPoleFreed = 0x7313201C72B220D6ull, kPoleFreeEvt = 0xD4BE604FFEC5B49Cull;
        std::vector<uint64_t> g_poles;                     // the release points of this encounter
        std::unordered_set<uint64_t> g_polesFreed, g_polesRx;   // told / known by both; the partner's, not yet applied here
        float g_nextPole = 0.0f, g_nextPoleScan = 0.0f;

        // ---- traps + hazards ----------------------------------------------------------------------------------
        // Each PC had its own tripwire bombs and barrels: one the partner set off stayed armed here (and could blow up later),
        // and when both went off the partner was hurt twice (own blast + ours through its copy). Now the HOST's blast is the
        // only real one. ProcessTripWire (vtable exe+2B4AEB0, ctor exe+3F7BB0): OnEvent exe+3F8300 sets +0x618 (trigger) on
        // 'Attack / bullet hit / a touch by the player or a non-friendly; its update exe+3F8BA0 then calls Detonate exe+3F7D50
        // (one caller exe+3F8BD4, rax unused), which spawns an OWNERLESS explosion (def +0x610) through Explosion_Spawn
        // exe+3E0240 unless +0x619 is set -- the engine's own "restored as detonated" path (exe+3F871F) -- and sets +0x61A.
        // Barrels: ss-exploding-barrel 'explode -> dc spawn-explosion (Explosion_Spawn returns to exe+428E7F) with 'self in the
        // ExplosionDesc attacker handle +0x108/+0x110 (a grenade puts its thrower there: exe+11ADBD0). Explosion_Spawn returns
        // its first argument; the effects half (exe+3E0410, dc spawn-explosion-effects) never spawns the damaging process
        // (exe+3DFEF0).
        constexpr uintptr_t kRvaTripDetonate = 0x3F7D50, kRvaExplosionSpawn = 0x3E0240, kRvaTripWireVtbl = 0x2B4AEB0;
        constexpr uint8_t kTripDetonateSig[15] = { 0x48, 0x89, 0x5C, 0x24, 0x18, 0x48, 0x89, 0x74, 0x24, 0x20, 0x55, 0x41, 0x56, 0x41, 0x57 };
        constexpr uint8_t kExplosionSpawnSig[15] = { 0x48, 0x89, 0x5C, 0x24, 0x08, 0x48, 0x89, 0x74, 0x24, 0x10, 0x48, 0x89, 0x7C, 0x24, 0x18 };
        constexpr uintptr_t kRvaSpawnExplosionRet = 0x428E7F;         // dc spawn-explosion's Explosion_Spawn call returns here
        constexpr uintptr_t kRvaBreakableClassId = 0x3E06B78;         // the class bit is-breakable-collapsed? exe+417150 casts to (exe+84B8C0)
        constexpr uintptr_t kRvaWeaponClassId = 0x4194B68, kRvaProjectileClassId = 0x4196E18;   // ProcessWeaponBase (cast exe+42DD40), ProjectileProcess (cast exe+B794A9)
        SafetyHookInline g_hkTripDetonate, g_hkExplosionSpawn;
        thread_local bool t_ourHazard = false;                        // our own spawn-explosion: not captured
        std::atomic<bool> g_hazArmed{ false };                        // connected, in a No Return encounter (main thread writes)
        struct HazardReq { uint8_t kind; uint64_t obj; uint64_t def; float pos[3]; };
        std::vector<HazardReq> g_hazReq;                              // from the two hooks (any thread), under g_reqLock
        std::unordered_map<uint64_t, float> g_hazRemote;              // obj -> when the partner's event set it off here (no echo)
        float g_hazFxWindow = 0.0f;
        int g_hazFxSent = 0, g_hazLogs = 0;
        int g_hazCloudLogs = 0;

        // World position of a bound frame (a process's is at +0x100; ExplosionDesc +0x30): cached parent locator at +0x10
        // (pos, quat xyzw), local position at +0x30 -- what BoundFrame_GetLocator exe+133DB30 combines (it also refreshes the
        // parent, so it is not called from the hooks).
        bool FramePos(uintptr_t frame, float out[3])
        {
            float f[12] = {};
            if (!frame || !SafeRW(frame + 0x10, f, 32, false) || !SafeRW(frame + 0x30, f + 8, 16, false)) return false;
            const float* p = f; const float* q = f + 4; const float* v = f + 8;
            const float tx = 2.0f * (q[1] * v[2] - q[2] * v[1]), ty = 2.0f * (q[2] * v[0] - q[0] * v[2]), tz = 2.0f * (q[0] * v[1] - q[1] * v[0]);
            out[0] = p[0] + v[0] + q[3] * tx + (q[1] * tz - q[2] * ty);
            out[1] = p[1] + v[1] + q[3] * ty + (q[2] * tx - q[0] * tz);
            out[2] = p[2] + v[2] + q[3] * tz + (q[0] * ty - q[1] * tx);
            return std::isfinite(out[0]) && std::isfinite(out[1]) && std::isfinite(out[2]);
        }

        bool IsOfClass(uintptr_t obj, uintptr_t classIdRva)           // the engine's cast, by its class bit
        {
            uint32_t id = 0;
            uintptr_t table = 0;
            uint64_t bits = 0;
            if (!obj || !SafeRW(g_base + classIdRva, &id, sizeof id, false) || id > 4096
                || !SafeRW(obj + 0x40, &table, sizeof table, false) || !table
                || !SafeRW(table + 0x28 + (id >> 6) * 8, &bits, sizeof bits, false)) return false;
            return ((bits >> (id & 63)) & 1) != 0;
        }
        bool IsBreakable(uintptr_t obj) { return IsOfClass(obj, kRvaBreakableClassId); }   // exe+84B8C0

        void QueueHazard(uint8_t kind, uint64_t obj, uint64_t def, const float* pos)
        {
            HazardReq r{ kind, obj, def, {} };
            if (pos) memcpy(r.pos, pos, sizeof r.pos);
            std::lock_guard<std::mutex> lk(g_reqLock);
            if (g_hazReq.size() < 16) g_hazReq.push_back(r);
        }

        uintptr_t __fastcall hk_TripDetonate(uintptr_t self)
        {
            if (self && !t_ourHazard && g_hazArmed.load(std::memory_order_relaxed) && Rd<uint8_t>(self + 0x619) == 0) {
                const uint64_t name = Rd<uint64_t>(self + 0xC0);
                if (name) {
                    if (!net::session::IsHost()) Wr<uint8_t>(self + 0x619, 1);   // client: the engine's silent detonation; the host's blast is the real one
                    QueueHazard(kCoopHazardTripwire, name, Rd<uint64_t>(self + 0x610), nullptr);
                }
            }
            return g_hkTripDetonate.call<uintptr_t>(self);              // lesson: rax passed through
        }

        uintptr_t __fastcall hk_ExplosionSpawn(uintptr_t out, uintptr_t desc, uintptr_t outHandle, uintptr_t extra)
        {
            if (desc && !t_ourHazard && g_hazArmed.load(std::memory_order_relaxed)) {
                const uintptr_t ret = reinterpret_cast<uintptr_t>(_ReturnAddress()) - g_base;
                const uintptr_t ownRef = Rd<uintptr_t>(desc + 0x108);
                const uint32_t ownPid = Rd<uint32_t>(desc + 0x110);
                const uintptr_t owner = ownRef ? Rd<uintptr_t>(ownRef + 8) : 0;
                if (ret == kRvaSpawnExplosionRet && owner && ownPid && Rd<uint32_t>(owner + 0x94) == ownPid
                    && IsBreakable(owner) && (Rd<uint8_t>(owner + 0x640) & 1)) {   // an exploding barrel / gas tank ('self, collapsed)
                    if (const uint64_t name = Rd<uint64_t>(owner + 0xC0)) {
                        QueueHazard(kCoopHazardBarrel, name, Rd<uint64_t>(desc), nullptr);
                        if (!net::session::IsHost()) {                  // client: no blast of its own (the tick plays its effects)
                            Wr<uintptr_t>(out, 0); Wr<uint32_t>(out + 8, 0);   // = Explosion_Spawn's own "unknown def" result
                            if (outHandle) { Wr<uintptr_t>(outHandle, 0); Wr<uint32_t>(outHandle + 8, 0); Wr<uint32_t>(outHandle + 0xC, 1); }
                            return out;
                        }
                    }
                }
                else if (ret == kRvaSpawnExplosionRet && owner && ownPid && Rd<uint32_t>(owner + 0x94) == ownPid
                    && owner == static_cast<uintptr_t>(NetPlayers::LocalPtr())) {   // our explosive arrow (ss-explosive-arrow): a plain one flies there
                    float pos[3];
                    if (FramePos(desc + 0x30, pos)) QueueHazard(kCoopHazardFx, 0, Rd<uint64_t>(desc), pos);
                }
                else if (!ownRef && ret >= 0x1190000 && ret < 0x11D0000    // an ownerless projectile's blast (rain modifiers)
                    && Rd<uint64_t>(desc) != 0xC4A1FFFB4A0815A8ull) {       // not the bombs-on-death card's: the partner's game throws its own
                    float pos[3];
                    if (FramePos(desc + 0x30, pos)) QueueHazard(kCoopHazardFx, 0, Rd<uint64_t>(desc), pos);
                }
            }
            return g_hkExplosionSpawn.call<uintptr_t>(out, desc, outHandle, extra);
        }

        // what ProcessTripWire::OnEvent does for 'Attack (exe+3F84B0): wake (vt+0x358 = exe+1AFF310), +0x618, [exe+1B03F90()+0x320] |= 2
        void TriggerTripWire(uintptr_t o)
        {
            using Fn = uintptr_t(__fastcall*)(uintptr_t);
            const uintptr_t vt = Rd<uintptr_t>(o);
            const Fn resume = vt ? reinterpret_cast<Fn>(Rd<uintptr_t>(vt + 0x358)) : nullptr;
            if (!resume) return;
            __try { resume(o); }
            __except (EXCEPTION_EXECUTE_HANDLER) { return; }
            Wr<uint8_t>(o + 0x618, 1);                                // stores through Wr, clang's __try covers calls only
            uintptr_t a = 0;
            __try { a = GameFn<Fn>(0x1B03F90)(o); }
            __except (EXCEPTION_EXECUTE_HANDLER) { return; }
            if (a) Wr<uint8_t>(a + 0x320, static_cast<uint8_t>(Rd<uint8_t>(a + 0x320) | 2u));
        }

        void KillProcess(uintptr_t o)                                 // Process_KillHandle exe+1341480 (as enemysync DropHeldSac)
        {
            struct { uintptr_t ref; uint32_t pid; uint32_t hi; } h{ Rd<uintptr_t>(o + 0x80), Rd<uint32_t>(o + 0x94), 0 };
            if (!h.ref || !h.pid) return;
            __try { GameFn<void(__fastcall*)(const void*)>(0x1341480)(&h); }
            __except (EXCEPTION_EXECUTE_HANDLER) {}
        }

        // The explosion definition of that id, 0 = none here. The engine's own lookup reads through a null for an id it does not
        // know, and takes any other definition for an explosion. The type id is stored right before the data (its type checks
        // read it there).
        uintptr_t ExplosionDef(uint64_t id)
        {
            __try {
                const uintptr_t* slot = GameFn<const uintptr_t* (__fastcall*)(uint64_t)>(0x1356D60)(id);
                const uintptr_t def = slot ? Rd<uintptr_t>(reinterpret_cast<uintptr_t>(slot)) : 0;
                return def && Rd<uint64_t>(def - 8) == 0xF7048B2CC55472CAull ? def : 0;
            }
            __except (EXCEPTION_EXECUTE_HANDLER) { return 0; }
        }

        void PlayHazardFx(const CoopHazardEvent& e)                   // look, sound and enemy hearing of the blast, no damage
        {
            if (!ExplosionDef(e.def)) return;
            DC::Call<"spawn-explosion-effects">(MEMORY::ALLOC_VECTOR({ e.pos[0], e.pos[1], e.pos[2] }), e.def, 0ull, 0ull, 0ull);
        }

        // lingering hazards of an ownerless blast. A molotov's fire pool comes with the effects above (Explosion_SpawnEffects
        // exe+3E0410 spawns the definition's ss-fx-molotovs script, which add-flame's the damaging flames). A CLOUD does not: Explosion_Spawn
        // exe+3E0240 spawns it itself when the definition has one (+0x1C0, read via exe+1357750; only the pustule / spore bomb has one)
        // through Cloud_SpawnFromExplosion exe+11B4C30(locator pos+quat, cloud id, particle handle) -> Process_SpawnProcess +
        // Cloud_Init exe+11B3F70 with owner 0. So the partner's pustule rain left no gas here. Ownerless like the sender's: its spore
        // ticks (kind 3) hurt our player and our enemies here; follower copies and the partner's puppet get 0 (net-hooks hk_PostAttack).
        bool SpawnHazardCloud(const CoopHazardEvent& e)
        {
            using CloudFn = void(__fastcall*)(const float*, uint64_t, const uint64_t*);
            alignas(16) const float loc[8] = { e.pos[0], e.pos[1], e.pos[2], 1.0f, 0.0f, 0.0f, 0.0f, 1.0f };
            alignas(16) const uint64_t fx[2] = { 0, 0x100000000ull };   // what Explosion_Spawn passes without a particle handle
            __try {
                const uintptr_t def = ExplosionDef(e.def);
                const uint64_t cloud = def ? Rd<uint64_t>(def + 0x1C0) : 0;   // Rd, clang's __try covers calls only
                if (!cloud) return false;
                GameFn<CloudFn>(0x11B4C30)(loc, cloud, fx);
                return true;
            }
            __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
        }

        void TickHazards()
        {
            g_hazArmed.store(net::session::IsConnected() && ActiveEncounter(), std::memory_order_relaxed);
            std::vector<HazardReq> reqs;
            {
                std::lock_guard<std::mutex> lk(g_reqLock);
                reqs.swap(g_hazReq);
            }
            if (reqs.empty() || !g_hazArmed.load(std::memory_order_relaxed)) return;
            const bool host = net::session::IsHost();
            for (const HazardReq& q : reqs) {
                CoopHazardEvent e{};
                e.encEpoch = coop::enemies::EncounterEpoch();
                e.kind = q.kind; e.obj = q.obj; e.def = q.def;
                memcpy(e.pos, q.pos, sizeof e.pos);
                if (q.kind == kCoopHazardFx) {
                    if (g_clock >= g_hazFxWindow) { g_hazFxWindow = g_clock + 1.0f; g_hazFxSent = 0; }
                    if (++g_hazFxSent > 8) continue;
                }
                else {
                    auto it = g_hazRemote.find(q.obj);
                    if (it != g_hazRemote.end() && g_clock - it->second < 5.0f) continue;   // the partner's event set it off here
                    const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(q.obj));
                    if (!o || !FramePos(o + 0x100, e.pos)) continue;
                    if (!host && e.def) PlayHazardFx(e);              // ours was made harmless: its look and sound
                }
                if (!CoopHazardOk(e)) continue;
                net::session::SendEvent(NEVT_COOP_HAZARD, e);
                if (g_hazLogs < 400) TO1_LOG("[hazard] %s %016llX went off here (def %016llX at %.1f %.1f %.1f)%s -> partner #%d\n",
                    q.kind == kCoopHazardTripwire ? "tripwire" : q.kind == kCoopHazardBarrel ? "barrel" : "ownerless blast",
                    static_cast<unsigned long long>(q.obj), static_cast<unsigned long long>(q.def), e.pos[0], e.pos[1], e.pos[2],
                    (q.kind != kCoopHazardFx && !host) ? " harmless (the host's blast is real)" : "", ++g_hazLogs);
            }
        }

        // ---- breakable glass / rigid bodies ----------------------------------------------------------------
        // A window broke only on the PC whose bullet, throw, melee, vault or enemy (npc-request-break-glass-from-cover) broke it;
        // the partner's replayed bullets break it there too, but melee / vault / cover breaks and every break by an enemy the
        // other PC runs did not. The engine's own MP path (SendNetEventSyncBreakable exe+938CD0 / +93AEA0, BreakableAttack*
        // exe+931CB0..9320F0) has no caller left. All breaks reach BodyBreak exe+20FCBC0(ctx, hit) (5 callers; returns al = 1
        // when it ran, 0 when the body has no live owner). The receiver does what RB_Break exe+1E7ACB0 does after its strength
        // check: PhysLock exe+1A77CB0(1), BreakCtx_Init exe+20FCB50(ctx, body), BodyBreak, PhysUnlock exe+1A77E50 -- on its body
        // of the same index (bit 19 of +0xC8 = breakable, bit 20 = broken: a body breaks once, so echoes / both-PC breaks no-op).
        // Its own shards, effects and glass sound play (the sender's are never forwarded: audiosync skips object sounds); hit
        // +0x40 / +0x44 (attacker faction, 0xFF = none as exe+1E7B060 uses) are cleared, so nobody is credited, and the AI noise
        // posted while it runs is dropped (hk_PostNoise). No damage path (shards are cosmetic).
        constexpr uintptr_t kRvaBodyBreak = 0x20FCBC0, kRvaBreakCtxInit = 0x20FCB50, kRvaPhysLock = 0x1A77CB0, kRvaPhysUnlock = 0x1A77E50;
        constexpr uint8_t kBodyBreakSig[15] = { 0x41, 0x55, 0x55, 0x56, 0x57, 0x41, 0x54, 0x41, 0x56, 0x41, 0x57, 0x48, 0x81, 0xEC, 0xF0 };
        constexpr uint8_t kBreakCtxInitSig[10] = { 0x48, 0x89, 0x11, 0x4C, 0x8B, 0x82, 0xD8, 0x00, 0x00, 0x00 };
        constexpr uint8_t kPhysLockSig[6] = { 0x40, 0x57, 0x48, 0x83, 0xEC, 0x30 };
        constexpr uint8_t kPhysUnlockSig[7] = { 0x48, 0x83, 0xEC, 0x28, 0x48, 0x83, 0x3D };
        SafetyHookInline g_hkBodyBreak;
        thread_local bool t_ourGlass = false;                         // we are breaking the partner's body: not captured, no AI noise
        struct GlassReq { uint64_t obj; uint32_t pid; uint16_t body; uint8_t hit[64]; };
        std::vector<GlassReq> g_glassReq;                             // from the hook (any thread), under g_reqLock
        int g_glassRxLogs = 0;

        bool GlassOwner(uintptr_t body, uintptr_t& proc, int& idx)    // the live owner process (as BodyBreak checks it) + body index
        {
            const uintptr_t x = Rd<uintptr_t>(body + 0x68);
            const uintptr_t ref = x ? Rd<uintptr_t>(x + 0x80) : 0;
            const uint32_t pid = x ? Rd<uint32_t>(x + 0x94) : 0;
            proc = ref && pid ? Rd<uintptr_t>(ref + 8) : 0;
            if (!proc || Rd<uint32_t>(proc + 0x94) != pid) return false;
            const uintptr_t grp = Rd<uintptr_t>(proc + 0x258);
            idx = grp ? CoopGlassBodyIndex(body, Rd<uintptr_t>(grp + 0x60), Rd<uint32_t>(grp + 0x14)) : -1;
            return idx >= 0;
        }

        // All six retail Breakable vtables call +84BEF0 directly or via
        // their +58 Init override. A single rigid body alone is not enough:
        // thrown bottles and bricks also reach BodyBreak with a runtime SID.
        // They shatter in several bodies too, and so does a worn-out weapon in the hand: each PC's copy breaks by itself.
        bool LevelGlassOwner(uintptr_t proc)
        {
            const uintptr_t group = Rd<uintptr_t>(proc + 0x258);
            return group && !IsOfClass(proc, kRvaWeaponClassId) && !IsOfClass(proc, kRvaProjectileClassId) && LevelBreakable(Rd<uintptr_t>(proc) - g_base, Rd<uint32_t>(group + 0x14));
        }

        uintptr_t __fastcall hk_BodyBreak(uintptr_t ctx, uintptr_t hit)
        {
            GlassReq q{};
            bool want = false;
            if (ctx && hit && !t_ourGlass && g_hazArmed.load(std::memory_order_relaxed)) {
                uintptr_t proc = 0;
                int idx = -1;
                if (GlassOwner(Rd<uintptr_t>(ctx), proc, idx) && (q.obj = Rd<uint64_t>(proc + 0xC0)) && LevelGlassOwner(proc)) {
                    q.pid = Rd<uint32_t>(proc + 0x94);
                    want = q.pid && SafeRW(hit, q.hit, sizeof q.hit, false);
                }
                q.body = static_cast<uint16_t>(idx);
            }
            const uintptr_t r = g_hkBodyBreak.call<uintptr_t>(ctx, hit);   // al = ran (lesson: rax passed through)
            if (want && (r & 0xFF)) {
                std::lock_guard<std::mutex> lk(g_reqLock);
                if (g_glassReq.size() < 64) g_glassReq.push_back(q);
            }
            return r;
        }

        // the owner's name (+0xC0) differs between the PCs (2-PC run: 8 of 8 "[glass] partner's body ...: not found
        // here"; one pane at -62 1.3 140 was 9CF7D752F63F41B8 on the host and 98F4BA625A471DE8 on the client), so the receiver also finds
        // the owner by position. Breakable_Init exe+84BEF0 (base Init of SimpleBreakable / BigBreakable / exe+84BB30 / exe+11439A0; its
        // 4 direct callers read the out block, not rax; rax passed through) records every breakable process; stale entries are
        // rejected by the live-owner check BodyBreak itself makes (GlassOwner).
        constexpr uintptr_t kRvaBreakableInit = 0x84BEF0;
        constexpr uint8_t kBreakableInitSig[15] = { 0x48, 0x8B, 0xC4, 0x48, 0x89, 0x58, 0x20, 0x55, 0x56, 0x57, 0x41, 0x54, 0x41, 0x55, 0x41 };
        SafetyHookInline g_hkBreakableInit;
        constexpr int kBreakableRing = 2048;
        // the engine's process handle (+0x80 -> +8 = the process, +0x94 = its id; both set before Init, exe+14CDC3B). The address
        // alone was lost for good at the first heap move (exe+14476D0), and Reset() emptied the list after the new map had filled it:
        // 0 of 22 owners found by position in the 2-PC runs.
        struct BreakableRef { uintptr_t ref; uint32_t pid; };
        BreakableRef g_breakables[kBreakableRing] = {};               // under g_reqLock
        int g_breakableNext = 0;

        uintptr_t __fastcall hk_BreakableInit(uintptr_t self, uintptr_t out, uintptr_t info)
        {
            const uintptr_t r = g_hkBreakableInit.call<uintptr_t>(self, out, info);
            if (self) {
                std::lock_guard<std::mutex> lk(g_reqLock);
                g_breakables[g_breakableNext] = { Rd<uintptr_t>(self + 0x80), Rd<uint32_t>(self + 0x94) };
                g_breakableNext = (g_breakableNext + 1) % kBreakableRing;
            }
            return r;
        }

        // the live recorded breakable whose frame is within 0.5 m of the sender's owner and that has body index `body`; 0 = none
        uintptr_t GlassOwnerAt(const float at[3], uint16_t body)
        {
            std::vector<BreakableRef> all;
            {
                std::lock_guard<std::mutex> lk(g_reqLock);
                all.assign(std::begin(g_breakables), std::end(g_breakables));
            }
            uintptr_t best = 0;
            float bestD = 0.25f;
            for (const BreakableRef& b : all) {
                const uintptr_t o = b.ref && b.pid ? Rd<uintptr_t>(b.ref + 8) : 0;
                if (!o || Rd<uint32_t>(o + 0x94) != b.pid) continue;  // gone
                float p[3] = {};
                const uintptr_t grp = Rd<uintptr_t>(o + 0x258);
                const uint32_t n = grp ? Rd<uint32_t>(grp + 0x14) : 0;
                const uintptr_t arr = grp ? Rd<uintptr_t>(grp + 0x60) : 0;
                if (!arr || body >= n || n > kCoopGlassMaxBodies || !FramePos(o + 0x100, p)) continue;
                const float dx = p[0] - at[0], dy = p[1] - at[1], dz = p[2] - at[2], d = dx * dx + dy * dy + dz * dz;
                uintptr_t live = 0;
                int idx = -1;
                if (d < bestD && GlassOwner(arr + body * kCoopGlassBodyStride, live, idx) && live == o && idx == body) { bestD = d; best = o; }
            }
            return best;
        }

        bool BreakBodyHere(uintptr_t body, const uint8_t* hit64)     // RB_Break exe+1E7ACB0's tail without its strength check
        {
            alignas(16) uint8_t hit[0x50] = {};
            memcpy(hit, hit64, 64);
            hit[0x44] = 0xFF;                                          // no attacker faction (+0x40 stays 0)
            alignas(16) uintptr_t ctx[3] = {};
            uint8_t ok = 0;
            __try {
                GameFn<void(__fastcall*)(uint8_t)>(kRvaPhysLock)(1);
                t_ourGlass = true;                             // after the lock: waiting for it can move us to another thread
                __try {
                    GameFn<uintptr_t(__fastcall*)(uintptr_t*, uintptr_t)>(kRvaBreakCtxInit)(ctx, body);
                    ok = static_cast<uint8_t>(g_hkBodyBreak.call<uintptr_t>(reinterpret_cast<uintptr_t>(ctx), reinterpret_cast<uintptr_t>(hit)));
                }
                __finally { GameFn<uintptr_t(__fastcall*)()>(kRvaPhysUnlock)(); }
            }
            __except (EXCEPTION_EXECUTE_HANDLER) { ok = 0; }
            t_ourGlass = false;
            return ok != 0;
        }

        void TickGlass()
        {
            std::vector<GlassReq> reqs;
            {
                std::lock_guard<std::mutex> lk(g_reqLock);
                reqs.swap(g_glassReq);
            }
            if (reqs.empty() || !g_hazArmed.load(std::memory_order_relaxed)) return;
            int sent = 0;
            for (const GlassReq& q : reqs) {
                CoopGlassEvent e{};
                e.encEpoch = coop::enemies::EncounterEpoch();
                e.body = q.body; e.obj = q.obj;
                memcpy(e.hit, q.hit, sizeof e.hit);
                const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(q.obj));
                if (!o || Rd<uint32_t>(o + 0x94) != q.pid || !FramePos(o + 0x100, e.objPos) || !CoopGlassOk(e) || ++sent > 24) continue;   // shortcut: a big blast's extra bodies dropped (the partner's own replayed blast breaks them)
                net::session::SendEvent(NEVT_COOP_GLASS, e);
            }
        }

        // ---- player trap mines ----------------------------------------------------------------------------
        // A planted trap mine is a ProjectileThrowable (vtable exe+2DBB870, 0x1720 B, item 'trap-bomb) placed by Plant
        // exe+11CB7D0 (player exe+C5A4F8, dc spawn-trap-mine exe+6505C0, NPC exe+7290FF); its planted state (Enter exe+11CC470)
        // sets +0xB30 = 1, +0xB38 = plant tick. Update exe+11CDE00: armed = +0x1678 < 0 (init exe+11C7A52); after the arm delay
        // (exe+4104B70) a Character in its probe (+0x900) sets +0x1670 = now, +0x1678 = fuse (exe+4104B74) + beep; once
        // (now - +0x1670) > +0x1678 it tail-calls Explode exe+11C6420(this, 0, 0, 0) (void; also from 'Attack = shot / blast,
        // OnEvent exe+11C54F0), which spawns the blast with the owner +0x6C0 as attacker and kills the mine. The engine's own
        // disarm (dc disable-trap-bomb-detonation, flag exe+4104C0F) writes +0x1678 = -1 every frame.
        // The PLANTER's mine is the only real one. The other PC gets a proxy: spawn-trap-mine(bullet def +0x768, the planter's
        // copy, frame) -> its blast names the copy as attacker -> SkipCoopBlast / ZeroCoopBlastDamage make it harmless (look,
        // sound, enemy hearing stay). Proxy fuse / blast there -> op 2 -> the real mine goes off at once; the real blast ->
        // op 3 -> the proxy goes off. Enemy damage reaches both PCs through TickDamage (absolute health), players through
        // the copy relay -- exactly once, for host- and client-owned enemies alike.
        constexpr uintptr_t kRvaTrapPlant = 0x11CB7D0, kRvaThrowableExplode = 0x11C6420;
        constexpr uint8_t kTrapPlantSig[15] = { 0x48, 0x8B, 0xC4, 0x48, 0x89, 0x58, 0x10, 0x56, 0x57, 0x41, 0x56, 0x48, 0x81, 0xEC, 0x10 };
        constexpr uint8_t kThrowableExplodeSig[15] = { 0x40, 0x55, 0x53, 0x56, 0x57, 0x41, 0x54, 0x41, 0x56, 0x41, 0x57, 0x48, 0x8D, 0xAC, 0x24 };
        constexpr int kMaxMines = 16;
        constexpr float kMineFriendRadius = 4.0f;                     // fuse started with no enemy this close = a friendly stepped on it
        SafetyHookInline g_hkTrapPlant, g_hkThrowableExplode;
        thread_local bool t_spawnProxy = false;                       // our own spawn-trap-mine call: Plant reports the proxy
        thread_local uintptr_t t_spawnedProxy = 0;
        std::atomic<uint32_t> g_mineOwnPid[kMaxMines], g_mineProxyPid[kMaxMines];   // for the Explode hook (main thread writes)
        std::atomic<bool> g_proxyLive{ false };                       // connected + armed + the partner's copy exists
        struct MineHandle { uintptr_t ref = 0; uint32_t pid = 0; };   // the engine's process handle: ref +8 = process, its +0x94 = pid
        struct MineReq { uint8_t proxy; MineHandle h; float pos[3]; };
        std::vector<MineReq> g_minePlantReq, g_mineBoomReq;           // from the two hooks (any thread), under g_reqLock
        struct OwnMine { uint16_t id = 0; MineHandle h; bool sent = false, fuse = false; uint64_t expl = 0; };
        std::vector<OwnMine> g_ownMines;
        struct ProxyMine { uint8_t slot = 0; uint16_t id = 0; MineHandle h; bool tried = false, trigSent = false, fuse = false, done = false;
                           uint64_t bullet = 0, expl = 0; float pos[3] = {}, rot[4] = {}; float at = 0.0f; };
        std::vector<ProxyMine> g_proxies;                             // the partner's mines (done = went off / gone, kept 10 s: no double effects)
        uint16_t g_mineSeq = 0;
        int g_mineLogs = 0;

        uintptr_t MineProc(const MineHandle& h)
        {
            const uintptr_t p = (h.ref && h.pid) ? Rd<uintptr_t>(h.ref + 8) : 0;
            return (p && Rd<uint32_t>(p + 0x94) == h.pid) ? p : 0;
        }

        void MinePid(std::atomic<uint32_t>* table, uint32_t oldPid, uint32_t newPid)
        {
            for (int i = 0; i < kMaxMines; ++i)
                if (table[i].load(std::memory_order_relaxed) == oldPid) { table[i].store(newPid, std::memory_order_relaxed); return; }
        }

        uintptr_t __fastcall hk_TrapPlant(uintptr_t self, const float* pos, const float* normal, float p4, uintptr_t p5)
        {
            const uintptr_t r = g_hkTrapPlant.call<uintptr_t>(self, pos, normal, p4, p5);   // void; rax passed through
            if (!self) return r;
            if (t_spawnProxy) { t_spawnedProxy = self; return r; }
            const MineHandle owner{ Rd<uintptr_t>(self + 0x6C0), Rd<uint32_t>(self + 0x6C8) };   // TrapProbeReady exe+11CC8C0 checks it alive
            const uintptr_t local = NetPlayers::LocalPtr();
            if (local && g_hazArmed.load(std::memory_order_relaxed) && MineProc(owner) == local) {
                MineReq q{ 0, { Rd<uintptr_t>(self + 0x80), Rd<uint32_t>(self + 0x94) }, {} };
                std::lock_guard<std::mutex> lk(g_reqLock);
                if (g_minePlantReq.size() < kMaxMines) g_minePlantReq.push_back(q);
            }
            return r;
        }

        uintptr_t __fastcall hk_ThrowableExplode(uintptr_t self, uintptr_t frame, uintptr_t a3, uintptr_t a4)
        {
            const uint32_t pid = self ? Rd<uint32_t>(self + 0x94) : 0;
            int own = -1, proxy = -1;
            for (int i = 0; pid && i < kMaxMines; ++i) {
                if (g_mineOwnPid[i].load(std::memory_order_relaxed) == pid) own = i;
                if (g_mineProxyPid[i].load(std::memory_order_relaxed) == pid) proxy = i;
            }
            if (proxy >= 0 && !(g_proxyLive.load(std::memory_order_relaxed) && net::session::IsConnected())) {
                Wr<float>(self + 0x1678, -1.0f);                      // no copy to name as attacker: its blast would be real -> none
                return 0;
            }
            if (own >= 0 || proxy >= 0) {
                MineReq q{ static_cast<uint8_t>(proxy >= 0), { 0, pid }, {} };
                FramePos(self + 0x100, q.pos);
                std::lock_guard<std::mutex> lk(g_reqLock);
                if (g_mineBoomReq.size() < 2 * kMaxMines) g_mineBoomReq.push_back(q);
            }
            return g_hkThrowableExplode.call<uintptr_t>(self, frame, a3, a4);
        }

        // the explosion of a projectile def: Explode's def = exe+11A2CC0 = *lookup exe+1356D60(+0x768), desc[0] = def +0xA0.
        // 0 = not known here (the lookup's null would crash the mine's own update: no proxy then)
        uint64_t MineExplosionOf(uint64_t bullet)
        {
            uint64_t e = 0;
            if (!bullet) return 0;
            __try {
                const uintptr_t* slot = GameFn<const uintptr_t* (__fastcall*)(uint64_t)>(0x1356D60)(bullet);
                const uintptr_t def = slot ? Rd<uintptr_t>(reinterpret_cast<uintptr_t>(slot)) : 0;   // clang's __try covers calls only
                e = def ? Rd<uint64_t>(def + 0xA0) : 0;
            }
            __except (EXCEPTION_EXECUTE_HANDLER) { e = 0; }
            return ExplosionDef(e) ? e : 0;                       // else `bullet` names something that is no throwable
        }

        // the update's own explode test (exe+11CDE43): planted, fuse > 0, (now - +0x1670) * k > fuse -> tick 0 + 10 ms = next update
        bool SetOffMine(uintptr_t p)
        {
            if (!p || !Rd<uint8_t>(p + 0xB30) || Rd<float>(p + 0x1678) > 0.0f) return false;   // not planted / its fuse already runs
            Wr<int64_t>(p + 0x1670, 0);
            return Wr<float>(p + 0x1678, 0.01f);
        }

        // a friendly in the probe: armed again the engine's way (+0x1678 = -1) and the arm delay restarted from the trigger
        // tick (+0xB38 = +0x1670), so the probe sleeps for the arm delay instead of beeping every frame
        void RearmMine(uintptr_t p)
        {
            Wr<int64_t>(p + 0xB38, Rd<int64_t>(p + 0x1670));
            Wr<float>(p + 0x1678, -1.0f);
        }

        bool EnemyNear(const float* pos, float r)
        {
            for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                if (!npc || !ENTITY::DOES_EXIST(npc) || !(ENTITY::GET_HEALTH(npc) > 0.0f)) continue;
                bool copy = false;
                for (NetPlayer& pl : NetPlayers::Remotes()) copy |= (pl.npcSid == npc);
                if (copy || coop::enemies::IsRemoteBuddyCopyPtr(static_cast<uintptr_t>(DcManager::LookupObject(npc)))) continue;
                const Vector3 at = LOCATOR::GET_TRANSFORM(npc).Position;
                const float dx = at.x - pos[0], dy = at.y - pos[1], dz = at.z - pos[2];
                if (dx * dx + dy * dy + dz * dz <= r * r) return true;
            }
            return false;
        }

        void KillMine(const MineHandle& h)                            // Process_KillHandle exe+1341480 (as KillProcess)
        {
            struct { uintptr_t ref; uint32_t pid; uint32_t hi; } k{ h.ref, h.pid, 0 };
            if (!MineProc(h)) return;
            __try { GameFn<void(__fastcall*)(const void*)>(0x1341480)(&k); }
            __except (EXCEPTION_EXECUTE_HANDLER) {}
        }

        void SendMine(uint8_t op, uint16_t id, uint64_t bullet, uint64_t expl, const float* pos, const float* rot, uint8_t to = kBroadcastSlot)
        {
            CoopTrapMineEvent e{};
            e.encEpoch = coop::enemies::EncounterEpoch();
            e.op = op; e.mineId = id; e.bullet = bullet; e.expl = expl;
            if (pos) memcpy(e.pos, pos, sizeof e.pos);
            if (rot) memcpy(e.rot, rot, sizeof e.rot); else e.rot[3] = 1.0f;
            if (CoopTrapMineOk(e)) net::session::SendEvent(NEVT_COOP_TRAPMINE, e, to);
        }

        void TrySpawnProxy(ProxyMine& m)
        {
            NetPlayer& pl = NetPlayers::BySlot(m.slot);
            if (m.tried || m.done || !pl.IsActiveRemote() || !pl.spawned || !pl.npcSid) return;   // retried once the copy exists
            m.tried = true;
            if (!MineExplosionOf(m.bullet)) {
                if (g_mineLogs < 400) TO1_LOG("[trapmine] partner's mine %u: def %016llX unknown here -> effects only #%d\n", m.id, static_cast<unsigned long long>(m.bullet), ++g_mineLogs);
                return;
            }
            int freeSlot = -1;
            for (int i = 0; i < kMaxMines && freeSlot < 0; ++i) if (!g_mineProxyPid[i].load(std::memory_order_relaxed)) freeSlot = i;
            if (freeSlot < 0) return;
            t_spawnProxy = true; t_spawnedProxy = 0;
            DC::Call<"spawn-trap-mine">(m.bullet, pl.npcSid, MEMORY::ALLOC_BOUND_FRAME({ m.pos[0], m.pos[1], m.pos[2] }, { m.rot[0], m.rot[1], m.rot[2], m.rot[3] }));
            t_spawnProxy = false;
            const uintptr_t p = t_spawnedProxy;
            t_spawnedProxy = 0;
            if (!p) {
                if (g_mineLogs < 400) TO1_LOG("[trapmine] partner's mine %u: spawn-trap-mine made no mine -> effects only #%d\n", m.id, ++g_mineLogs);
                return;
            }
            m.h = { Rd<uintptr_t>(p + 0x80), Rd<uint32_t>(p + 0x94) };
            if (!MineExplosionOf(Rd<uint64_t>(p + 0x768))) { KillMine(m.h); m.h = {}; return; }   // INFERRED +0x768 = arg 0: never keep one whose def is unknown
            g_mineProxyPid[freeSlot].store(m.h.pid, std::memory_order_relaxed);
            if (g_mineLogs < 400) TO1_LOG("[trapmine] partner's mine %u: proxy planted at %.2f %.2f %.2f (owner = its copy, harmless here) #%d\n",
                m.id, m.pos[0], m.pos[1], m.pos[2], ++g_mineLogs);
        }

        void TickTrapMines()
        {
            const bool armed = g_hazArmed.load(std::memory_order_relaxed);
            bool copy = false;
            for (NetPlayer& pl : NetPlayers::Remotes()) copy |= (pl.spawned && pl.npcSid != 0);
            g_proxyLive.store(armed && copy, std::memory_order_relaxed);
            std::vector<MineReq> plants, booms;
            {
                std::lock_guard<std::mutex> lk(g_reqLock);
                plants.swap(g_minePlantReq);
                booms.swap(g_mineBoomReq);
            }
            for (const MineReq& q : plants) {
                if (g_ownMines.size() >= kMaxMines) break;
                OwnMine m;
                m.id = ++g_mineSeq ? g_mineSeq : ++g_mineSeq;
                m.h = q.h;
                MinePid(g_mineOwnPid, 0, q.h.pid);
                g_ownMines.push_back(m);
            }
            for (const MineReq& q : booms) {
                if (!q.proxy) {
                    for (auto it = g_ownMines.begin(); it != g_ownMines.end(); ++it) {
                        if (it->h.pid != q.h.pid) continue;
                        if (armed && it->sent) SendMine(kCoopTrapMineBoom, it->id, 0, it->expl, q.pos, nullptr);
                        if (g_mineLogs < 400) TO1_LOG("[trapmine] our mine %u went off at %.2f %.2f %.2f (the real blast)%s #%d\n", it->id, q.pos[0], q.pos[1], q.pos[2],
                            (armed && it->sent) ? " -> partner" : "", ++g_mineLogs);
                        MinePid(g_mineOwnPid, it->h.pid, 0);
                        g_ownMines.erase(it);
                        break;
                    }
                }
                else for (ProxyMine& m : g_proxies) {
                    if (m.done || m.h.pid != q.h.pid) continue;
                    if (armed && !m.trigSent) SendMine(kCoopTrapMineTrigger, m.id, 0, 0, q.pos, nullptr, m.slot);   // shot / chain blast here
                    if (g_mineLogs < 400) TO1_LOG("[trapmine] partner's mine %u: proxy blew up here (harmless)%s #%d\n", m.id, m.trigSent ? "" : " -> partner sets off the real one", ++g_mineLogs);
                    MinePid(g_mineProxyPid, m.h.pid, 0);
                    m.trigSent = m.done = true; m.at = g_clock; m.h = {};
                    break;
                }
            }
            for (auto it = g_ownMines.begin(); it != g_ownMines.end();) {
                const uintptr_t p = MineProc(it->h);
                if (!p) {                                             // gone without a blast (cleanup): the proxy goes too
                    if (armed && it->sent) SendMine(kCoopTrapMineGone, it->id, 0, 0, nullptr, nullptr);
                    MinePid(g_mineOwnPid, it->h.pid, 0);
                    it = g_ownMines.erase(it);
                    continue;
                }
                float pos[3] = {}, rot[4] = { 0.0f, 0.0f, 0.0f, 1.0f };
                if (!Rd<uint8_t>(p + 0xB30) || !SafeRW(p + 0x16D0, pos, sizeof pos, false)) { ++it; continue; }   // not planted yet
                if (!it->sent && armed) {
                    SafeRW(p + 0x16E0, rot, sizeof rot, false);
                    const uint64_t bullet = Rd<uint64_t>(p + 0x768);
                    it->expl = MineExplosionOf(bullet);
                    it->sent = true;
                    SendMine(kCoopTrapMinePlant, it->id, bullet, it->expl, pos, rot);
                    if (g_mineLogs < 400) TO1_LOG("[trapmine] our mine %u planted at %.2f %.2f %.2f (def %016llX, blast %016llX) -> partner #%d\n", it->id, pos[0], pos[1], pos[2],
                        static_cast<unsigned long long>(bullet), static_cast<unsigned long long>(it->expl), ++g_mineLogs);
                }
                const float fuse = Rd<float>(p + 0x1678);
                if (fuse > 0.0f && !it->fuse) {
                    it->fuse = true;
                    if (armed && !EnemyNear(pos, kMineFriendRadius)) {   // the partner's copy / a buddy in its probe: not a trigger
                        RearmMine(p);
                        it->fuse = false;
                        if (g_mineLogs < 400) TO1_LOG("[trapmine] our mine %u: fuse started with no enemy within %.0f m -> armed again #%d\n", it->id, kMineFriendRadius, ++g_mineLogs);
                    }
                }
                else if (fuse < 0.0f) it->fuse = false;
                ++it;
            }
            for (auto it = g_proxies.begin(); it != g_proxies.end();) {
                if (it->done) {
                    if (g_clock - it->at > 35.0f) { it = g_proxies.erase(it); continue; }   // was 10 s; > the 30 s resend window
                    ++it; continue;
                }
                if (!it->h.ref) {                                     // not spawned yet (no copy so far)
                    if (armed) TrySpawnProxy(*it);
                    ++it; continue;
                }
                const uintptr_t p = MineProc(it->h);
                if (!p && armed && g_proxyLive.load(std::memory_order_relaxed) && !it->trigSent
                    && LOCATOR::GET_TRANSFORM(SID("player")).Position.distance(Vector3(it->pos[0], it->pos[1], it->pos[2])) <= 4.0f) {   // no blast and we stand at it: picked up
                    SendMine(kCoopTrapMineTaken, it->id, 0, 0, it->pos, nullptr, it->slot);
                    if (g_mineLogs < 400) TO1_LOG("[trapmine] partner's mine %u: picked up here -> the real one goes too #%d\n", it->id, ++g_mineLogs);
                }
                if (!p || !g_proxyLive.load(std::memory_order_relaxed)) {   // gone, or no copy any more: its blast would be real
                    if (p) KillMine(it->h);
                    MinePid(g_mineProxyPid, it->h.pid, 0);
                    it = g_proxies.erase(it);
                    continue;
                }
                const float fuse = Rd<float>(p + 0x1678);
                if (fuse > 0.0f && !it->fuse) {
                    it->fuse = true;
                    if (!EnemyNear(it->pos, kMineFriendRadius)) { RearmMine(p); it->fuse = false; }   // us / a buddy / the copy: not a trigger
                    else if (!it->trigSent) {
                        it->trigSent = true;
                        SendMine(kCoopTrapMineTrigger, it->id, 0, 0, it->pos, nullptr, it->slot);
                        if (g_mineLogs < 400) TO1_LOG("[trapmine] partner's mine %u: an enemy set off the proxy here -> partner sets off the real one #%d\n", it->id, ++g_mineLogs);
                    }
                }
                else if (fuse < 0.0f) it->fuse = false;
                ++it;
            }
        }

        uintptr_t __fastcall hk_Animate(uintptr_t ret, int argc, uint64_t* argv, uint64_t a4)
        {
            const uintptr_t r = g_hkAnimate.call<uintptr_t>(ret, argc, argv, a4);   // lesson: pass rax through
            if (!t_ourAnimate && argc >= 2 && argv && argv[0] && argv[1]) {
                for (const auto& w : g_watch) {
                    if (w.load(std::memory_order_relaxed) != argv[0]) continue;
                    std::lock_guard<std::mutex> lk(g_reqLock);
                    if (g_animReq.size() < 32) g_animReq.push_back({ argv[0], argv[1] });
                    break;
                }
            }
            return r;
        }

        void hk_DoorOpened(SafetyHookContext& ctx)
        {
            if (!ctx.rdi || !ctx.rbx || !net::session::IsConnected()) return;
            uint64_t door = 0;
            if (!SafeRW(ctx.rdi + 0xC0, &door, sizeof door, false) || !door) return;
            std::lock_guard<std::mutex> lk(g_reqLock);
            if (g_doorReq.size() < 16) g_doorReq.push_back({ door, static_cast<uint64_t>(ctx.rbx) });
        }

        bool IsPartnerCopy(uint64_t sid)
        {
            for (NetPlayer& p : NetPlayers::Remotes()) if (p.npcSid && p.npcSid == sid) return true;
            return false;
        }

        // animate_ params: one entry, key 0x3A = start phase (Animate_Impl exe+187D0F0 writes params+0x44; 0x16 is the END phase, +0x48)
        uint64_t PhaseParams(float phase)
        {
            const uint64_t arr = MEMORY::ALLOC_ARRAY(16, 1, 1);
            const uintptr_t slots = (arr && arr != ~0ull && Rd<uint32_t>(arr + 8) == 1) ? Rd<uintptr_t>(arr) : 0;
            const uintptr_t ent = slots ? Rd<uintptr_t>(slots) : 0;
            uint32_t key = 0x3Au;
            uint64_t val = 0;
            memcpy(&val, &phase, sizeof phase);
            if (!ent || !SafeRW(ent, &key, sizeof key, true) || !SafeRW(ent + 8, &val, sizeof val, true))
                return MEMORY::ALLOC_ARRAY(16, 1, 1);
            return arr;
        }

        void PlayObjHere(const CoopWorldObjAnim& a, bool restart)
        {
            if (a.anim == kPoleFreed) { g_polesRx.insert(a.obj); return; }   // applied in TickChainPoles
            const float ph = std::clamp(a.phase, 0.0f, 1.0f);
            if (restart) {
                t_ourAnimate = true;
                ANIMATION::ANIMATE(a.obj, a.anim, PhaseParams(ph));
                t_ourAnimate = false;
            }
            DC::Call<"set-animation-phase">(a.obj, ph, 0ull, a.anim);
            g_objMirror[a.obj] = { a.anim, a.seq, g_clock };
            // SHARED LOOT: a drawer / cabinet the partner searched is searched for both. Ours looked open but kept its prompt and
            // rolled a second content. 'reset / 'idle = the partner was hit before it opened (ss-openable-* melee-abort): usable again.
            if ((a.flags & kCoopWorldObjFinal) && coop::link::SharedLoot() && DC::Call<"process-get-type">(a.obj) == SID("OpenableObject")) {
                if (a.anim == SID("reset") || a.anim == SID("idle")) DC::Call<"interactable-enable">(a.obj);
                else DC::Call<"interactable-disable">(a.obj);
            }
        }

        bool ObjPacketOk(const CoopWorldObjAnim& a)
        {
            return a.obj && a.obj != SID("player") && a.anim && std::isfinite(a.phase) && a.phase >= -0.01f && a.phase <= 1.01f;
        }

        void NoteObjState(const CoopWorldObjAnim& a)       // host: the late-join / heal list keeps the final pose
        {
            if (!net::session::IsHost() || !(a.flags & kCoopWorldObjFinal)) return;
            for (CoopWorldObjAnim& o : g_objs) if (o.obj == a.obj) { o = a; return; }
            if (g_objs.size() < 128) g_objs.push_back(a);
        }

        void SendObj(const CoopWorldObjAnim& a)
        {
            CoopWorldObjList l{}; l.encEpoch = enemies::EncounterEpoch();
            l.count = 1;
            l.items[0] = a;
            net::session::SendEventRaw(NEVT_COOP_WORLDOBJ, &l, static_cast<uint8_t>(CoopWorldObjWireSize(1)));
            NoteObjState(a);
        }

        void TickWorldObjects()
        {
            const bool on = ActiveEncounter();   // the hideout bench / map table have their own sync
            // 1. what we are prompted for (10 Hz): the objects worth capturing
            if (g_clock >= g_nextWatch) {
                g_nextWatch = g_clock + 0.1f;
                const uint64_t ia = on ? DC::Call<"get-best-nearby-interactable">() : 0;   // exe+ACAF60: proc+0xC0
                int slot = -1, oldest = 0;
                for (int i = 0; i < kWatch; ++i) {
                    if (g_watch[i].load(std::memory_order_relaxed) == ia && ia && ia != ~0ull) slot = i;
                    if (g_watchAt[i] < g_watchAt[oldest]) oldest = i;
                    if (g_clock - g_watchAt[i] > 30.0f || !on) g_watch[i].store(0, std::memory_order_relaxed);
                }
                if (ia && ia != ~0ull && on) {
                    if (slot < 0) slot = oldest;
                    g_watch[slot].store(ia, std::memory_order_relaxed);
                    g_watchAt[slot] = g_clock;
                }
            }
            std::vector<AnimReq> reqs;
            {
                std::lock_guard<std::mutex> lk(g_reqLock);
                reqs.swap(g_animReq);
            }
            if (!on) { g_tracks.clear(); return; }
            const Vector3 me = LOCATOR::GET_TRANSFORM(SID("player")).Position;
            // 2. a clip just started on one of them, near us: follow it
            for (const AnimReq& q : reqs) {
                if (!coop::link::SharedLoot() && coop::enemies::IsCaptureSafe(q.obj)) continue;   // each opens his own: a clip of ours would shut his
                if (!ENTITY::DOES_EXIST(q.obj)) continue;
                const Vector3 o = LOCATOR::GET_TRANSFORM(q.obj).Position;
                const float dx = o.x - me.x, dy = o.y - me.y, dz = o.z - me.z;
                if (!(dx * dx + dy * dy + dz * dz < 6.0f * 6.0f)) continue;
                loot::NoteContainerOpen(o.x, o.y, o.z);
                auto it = std::find_if(g_tracks.begin(), g_tracks.end(), [&](const ObjTrack& t) { return t.obj == q.obj; });
                if (it == g_tracks.end()) { if (g_tracks.size() >= 4) continue; g_tracks.push_back({}); it = g_tracks.end() - 1; }
                *it = ObjTrack{};
                g_appliedObjs.insert(q.obj); // a late initial snapshot must never override our own interaction
                it->obj = q.obj; it->anim = q.anim; it->started = it->stillSince = g_clock; it->seq = ++g_objSeq;
            }
            // 3. 10 Hz: its phase goes out while it moves; the last pose once it stops (or after 20 s)
            if (g_clock < g_nextObjPoll) return;
            g_nextObjPoll = g_clock + 0.1f;
            for (size_t i = 0; i < g_tracks.size();) {
                ObjTrack& t = g_tracks[i];
                float ph = ENTITY::DOES_EXIST(t.obj) ? floatFromUint64(DC::Call<"get-animation-phase">(t.obj, 0ull, t.anim)) : -1.0f;
                const bool alive = std::isfinite(ph) && ph >= 0.0f && ph <= 1.0f;
                if (!alive) ph = t.lastPhase >= 0.0f ? t.lastPhase : 0.0f;
                if (std::fabs(ph - t.lastPhase) > 0.002f) t.stillSince = g_clock;
                t.lastPhase = ph;
                const bool done = !alive || ph >= 0.995f || g_clock - t.stillSince >= 0.5f || g_clock - t.started >= 20.0f;
                if (t.anim == SID("open") && ph <= 0.002f) {   // a cabinet held shut while the player steps up to it: the real clip comes as its own
                    if (done) g_tracks.erase(g_tracks.begin() + static_cast<ptrdiff_t>(i));
                    else ++i;
                    continue;
                }
                CoopWorldObjAnim a{};
                a.obj = t.obj; a.anim = t.anim; a.phase = ph; a.seq = t.seq; a.revision = ++t.revision;
                if (done) {
                    a.flags = kCoopWorldObjFinal;
                    SendObj(a);
                    g_tracks.erase(g_tracks.begin() + static_cast<ptrdiff_t>(i));
                    continue;
                }
                if (t.lastSentPhase < 0.0f || std::fabs(ph - t.lastSentPhase) >= 0.04f) { SendObj(a); t.lastSentPhase = ph; }
                ++i;
            }
        }

        void TickChainPoles()
        {
            if (!ActiveEncounter() || g_clock < g_nextPole) return;
            g_nextPole = g_clock + 0.25f;
            if (g_clock >= g_nextPoleScan) {               // every name the No Return levels use (level spawner records)
                g_nextPoleScan = g_clock + 10.0f;
                const size_t had = g_poles.size();
                g_poles.clear();
                for (const char* map : { "", "capitol-hill-", "hardware-" })
                    for (int n = 1; n < (*map ? 10 : 100); ++n) {
                        const uint64_t pole = SID((std::string(map) + "chained-inf-center-pole-" + std::to_string(n)).c_str());
                        if (ENTITY::DOES_EXIST(pole)) g_poles.push_back(pole);
                    }
                if (g_poles.size() != had) TO1_LOG("[chain] chained infected in this level: %d\n", static_cast<int>(g_poles.size()));
            }
            for (const uint64_t pole : g_poles) {
                if (g_polesFreed.count(pole)) continue;
                const uint64_t st = DC::Call<"get-script-state">(pole);
                const bool rx = g_polesRx.count(pole) != 0;
                if (rx && st == kPoleHeld) DC::Call<"send-event">(kPoleFreeEvt, pole);   // its state changes a frame later
                if (st != kPoleFreed) continue;
                g_polesFreed.insert(pole);
                if (!rx) {
                    CoopWorldObjAnim a{};
                    a.obj = pole; a.anim = kPoleFreed; a.phase = 1.0f; a.seq = ++g_objSeq; a.revision = 1; a.flags = kCoopWorldObjFinal;
                    SendObj(a);
                }
                TO1_LOG("[chain] infected at %016llX freed %s\n", static_cast<unsigned long long>(pole), rx ? "here too (partner did it)" : "here -> partner");
            }
        }

        void TickDoorOpeners()                             // a door an enemy opened goes to the partner too
        {
            std::vector<AnimReq> reqs;
            {
                std::lock_guard<std::mutex> lk(g_reqLock);
                reqs.swap(g_doorReq);
            }
            const bool host = net::session::IsHost();
            const uintptr_t lp = NetPlayers::LocalPtr();
            const uint64_t localName = lp ? Rd<uint64_t>(lp + 0xC0) : 0;
            for (const AnimReq& q : reqs) {
                const uint64_t door = q.obj, opener = q.anim;
                if (!host) g_appliedDoors.insert(door);    // open here already: the host's list would shut it and swing it open again
                if (opener == SID("player") || opener == localName || IsPartnerCopy(opener) || IsRecentRemoteDoor(door)) continue;   // ours: exe+B63250 hook
                // the AI that moved this NPC runs here: host = everything not delegated to the client; client = its delegated enemies
                if (host ? coop::enemies::IsClientOwned(opener) : !coop::enemies::IsClientOwned(opener)) continue;
                DoorOpenEvent e{};
                e.doorSid = door;
                e.stateSid = 0;                            // the receiver's default open
                net::session::SendEvent(NEVT_OPEN_DOOR, LiveDoorEvent{ActiveEncounter() ? enemies::EncounterEpoch() : 0u,e});
                NoteDoorOpened(e);
                static int s_log = 0;
                if (s_log < 12) TO1_LOG("[door-npc] %016llX opened door %016llX -> partner #%d\n", static_cast<unsigned long long>(opener),
                    static_cast<unsigned long long>(door), ++s_log);
            }
        }

        uint8_t DoorWorld() { return !coop::InNoReturn() ? 0 : coop::InNoReturnHub() ? 1 : 2; }

        void SendLateJoinLists()
        {
            std::vector<DoorOpenEvent> doorsCopy;
            {
                std::lock_guard<std::mutex> lk(g_reqLock);   // g_doors is also written from hk_DoorOpen
                doorsCopy = g_doors;
            }
            for (size_t i = 0; i < doorsCopy.size(); i += kCoopDoorsPerEvent) {
                CoopDoorList l{};
                l.world = DoorWorld();
                l.epoch = l.world==2 ? coop::enemies::EncounterEpoch() : 0;
                l.count = static_cast<uint8_t>((std::min)(doorsCopy.size() - i, static_cast<size_t>(kCoopDoorsPerEvent)));
                memcpy(l.doors, &doorsCopy[i], l.count * sizeof(DoorOpenEvent));
                net::session::SendEventRaw(NEVT_COOP_DOORS, &l, static_cast<uint8_t>(DoorListSize(l.count)));
            }
            for (size_t i = 0; i < g_objs.size(); i += kCoopWorldObjPerEvent) {
                CoopWorldObjList l{}; l.encEpoch = enemies::EncounterEpoch();
                l.count = static_cast<uint8_t>((std::min)(g_objs.size() - i, static_cast<size_t>(kCoopWorldObjPerEvent)));
                for (uint8_t k = 0; k < l.count; ++k) { l.items[k] = g_objs[i + k]; l.items[k].flags |= kCoopWorldObjList; }
                net::session::SendEventRaw(NEVT_COOP_WORLDOBJ, &l, static_cast<uint8_t>(CoopWorldObjWireSize(l.count)));
            }
        }

        void OpenDoorHere(const DoorOpenEvent& e)
        {
            MarkRemoteDoor(e.doorSid);
            DC::Call<"send-event">(SID("open-door"), e.doorSid, MEMORY::NEW_BOXED_VALUE(BoxedValueType::kSymbol, e.stateSid));
        }

        // No Return changes level inside one session (Hideout <-> encounters, the same maps again in the next run). The
        // late-join lists were kept for the whole session: client re-sent 'open-door for earlier levels' doors at every new
        // placement ("[world] late join: opened 3 doors" in later encounters / the Hideout) and the host resent them every 10 s.
        // A door of the same map in a later run would open on the client only. The lists now belong to one No Return level.
        uint64_t g_lateKey = 0;
        void ResetLateListsOnNewLevel()
        {
            if (!coop::InNoReturn()) return;
            const uint64_t key = coop::InNoReturnHub() ? ~0ull : coop::enemies::EncounterEpoch();
            if (key == g_lateKey) return;
            g_lateKey = key;
            g_waitingDoors.clear();
            g_tracks.clear(); g_objMirror.clear(); g_received.clear();
            for (int i=0; i<kWatch; ++i) { g_watch[i].store(0); g_watchAt[i]=0; }
            {
                std::lock_guard<std::mutex> lk(g_reqLock);
                g_doors.clear(); g_remoteDoors.clear();
                g_animReq.clear(); g_doorReq.clear();
            }
            g_objs.clear();               // host
            g_poles.clear(); g_polesFreed.clear(); g_polesRx.clear(); g_nextPoleScan = 0.0f;
            g_pendingDoors.clear(); g_appliedDoors.clear(); g_pendingObjs.clear(); g_appliedObjs.clear();   // partner
        }

        void ApplyLateJoin()
        {
            const bool placed = coop::IsPlacedWithHost();
            if (!placed) { g_wasPlaced = false; return; }
            if (!g_wasPlaced) { g_wasPlaced = true; g_appliedDoors.clear(); g_appliedObjs.clear(); }   // a fresh load: apply everything again (+ objects)
            int opened = 0;
            for (const DoorOpenEvent& d : g_pendingDoors) {
                if (g_appliedDoors.count(d.doorSid) || !ENTITY::DOES_EXIST(d.doorSid)) continue;
                OpenDoorHere(d);
                ++opened;
            }
            if (opened) TO1_LOG("[world] late join: opened %d doors\n", opened);
            int posed = 0;                                 // objects the partner used, in their last pose
            for (const CoopWorldObjAnim& o : g_pendingObjs) {
                if (g_appliedObjs.count(o.obj) || !ENTITY::DOES_EXIST(o.obj)) continue;
                if (std::any_of(g_tracks.begin(),g_tracks.end(),[&](const ObjTrack& t){return t.obj==o.obj;})) continue;
                const auto live=g_received.find(o.obj);
                if (live!=g_received.end() && !live->second.final &&
                    (live->second.seq!=o.seq || live->second.revision>o.revision)) continue;
                g_appliedObjs.insert(o.obj);
                auto m = g_objMirror.find(o.obj);
                const bool same=m!=g_objMirror.end() && m->second.seq==o.seq && m->second.anim==o.anim;
                if (same && live!=g_received.end()) live->second.Accept(o.seq,o.revision,true);
                PlayObjHere(o, !same);
                ++posed;
            }
            if (posed) TO1_LOG("[world] late join: %d used objects posed\n", posed);
        }
    }

    // ---- supply drop ------------------------------------------------------------------------------------------
    // ss-assault-lockbox 'spawn-lockbox (event D1E4777876AE1341 from ss-assault-manager 'assault-recovery-phase, ss-siege-manager
    // and ss-survival-manager): lambda C30E5982598FE7DB picks, from the darray FA2709321D765F9C of 'rogue-lockbox-spawner
    // spawners, the NEAREST one more than 10 m from the LOCAL 'player that it cannot see (AC68EBA488D4806A raycasts + is-on-
    // screen?) and that is clear (3F66F7BB4844B2F4 spherecast); none -> a random one (4FC62CD876345934). So each PC dropped
    // its box near its own player. The host sends its pick; the client's box with the same number goes there (moved, or
    // respawned in the host's look when the looks differ). Each player opens his own box; what it holds goes through SHARED LOOT when that is on.
    namespace {
        constexpr StringId64 kLockbox = SID("ss-assault-lockbox-1");   // the script's own lambdas name it (3F12F78EE7450B2A, 9813348E7335BDA4)
        constexpr uint64_t kLbSpawnerVar = 0x8524AE8220210629ull, kLbBoxVar = 0xA142F29AC10C488Cull, kLbIaVar = 0x380FDB8DD38E253Eull;
        constexpr uint64_t kLbLookVar = 0x9EA1FD70DC57F29Full, kLbAltVar = 0x2A1B9B88C8D20AF8ull, kLbDictVar = 0x2B416532293C53DAull;
        constexpr uint64_t kLbUnopenedVar = 0x6CDDD7D6E8BD0BB0ull;   // 1 at spawn (AF20), 0 once opened (B4F8); HUNTED reads it (lambda 3F12)
        constexpr StringId64 kSurvivalMgr = SID("ss-survival-manager-1");
        constexpr uint64_t kKillsToDropVar = 0x7F5EFC7D0E7BFA05ull;  // HUNTED: starts at 3, -1 per 'npc-died (lambda 5658), at 0 a drop and 3 again (6998)
        struct SupplyDropState { uint32_t epoch = 0; uint16_t seq = 0, paired = 0, asked = 0; uint64_t box = 0, opened = 0; bool aligned = true, waitLogged = false; float seenAt = 0.0f, iaAt = -1.0f, askAt = 0.0f; CoopSupplyDropEvent last{}; };
        SupplyDropState g_sd;
        CoopSupplyDropEvent g_sdRx[8] = {};                // client: the host's drops by (seq - 1) & 7
        float g_sdRxAt = 0.0f;                             // ... when its newest one came
        float g_sdNext = 0.0f;
        int g_sdLogs = 0;

        uint64_t LbSym(uint64_t var)
        {
            const uint64_t v = DC::Call<"get-symbol">(var, kLockbox);
            return v == ~0ull ? 0 : v;
        }

        bool LevelLoaded(StringId64 level) { const uint64_t r = DC::Call<"is-level-loaded?">(level); return r != ~0ull && (r & 1) != 0; }

        uint64_t LockboxRegion(uint64_t spawner)           // 'spawn-lockbox lambda AE18: two spawners get their own interaction region
        {
            if (spawner == SID("rogue-lockbox-spawner-170") && LevelLoaded(SID("t2r-assault-level-pat-jackson-mainstreet-layout-1"))) return 0xECDF428D6F39E5C7ull;
            if (spawner == SID("rogue-lockbox-spawner-185") && LevelLoaded(SID("t2r-assault-level-pat-jackson-mainstreet-layout-2"))) return 0xECAC2D8D6F0E687Full;
            return 0;
        }

        void AlignSupplyDrop(const CoopSupplyDropEvent& h)
        {
            const uint64_t ours = LbSym(kLbSpawnerVar), look = LbSym(kLbLookVar);
            const int plan = coop::SupplyDropPlan(ours, h.spawner, look, h.look);
            const uintptr_t loc = plan == coop::kSupplyDropKeep || !DC::BoolResult(DC::Call<"get-spawner">(h.spawner)) ? 0 : LOCATOR::GET_SPAWNER_LOCATOR(h.spawner);   // answers 0,0,0 for a missing one
            const char* what = "same spawner and look here: kept";
            if (plan != coop::kSupplyDropKeep && (!loc || loc == ~0ull || !ENTITY::DOES_EXIST(g_sd.box))) what = "host's spawner / our box not found here: kept";
            else if (plan != coop::kSupplyDropKeep) {
                uint64_t nb = 0;
                if (plan == coop::kSupplyDropRespawn) {    // the look follows the spawner's tag (lambda AD68): the host's box, not ours
                    nb = DC::Call<"spawn-entity-at">(h.look, loc, 0ull);
                    if (nb == ~0ull) nb = 0;
                }
                if (nb) {                                  // the script's own steps for a new box (lambdas AB00 / B918 / AC08 / B398)
                    DC::Call<"kill-entity">(g_sd.box);
                    DC::Call<"set-symbol">(kLbBoxVar, nb, kLockbox);
                    DC::Call<"set-symbol">(kLbLookVar, h.look, kLockbox);
                    DC::Call<"set-boolean">(kLbAltVar, static_cast<uint64_t>(h.alt), kLockbox);   // its open clip + loot offsets ('opened-lockbox)
                    const uint64_t dict = LbSym(kLbDictVar), ia = LbSym(kLbIaVar);
                    if (dict && ia) DC::Call<"ddict-set">(dict, ia, MEMORY::NEW_BOXED_VALUE(BoxedValueType::kSymbol, nb));   // interactable -> box
                    DC::Call<"set-high-contrast-mode-type">(nb, 2);
                    g_sd.box = nb;
                    what = "respawned there in the host's look";
                }
                else {
                    DC::Call<"disable-nav-blocker-object">(g_sd.box);
                    LOCATOR::SET_OBJECT_LOCATOR(g_sd.box, loc);
                    what = plan == coop::kSupplyDropRespawn ? "moved there (the host's look did not spawn)" : "moved there";
                }
                DC::Call<"enable-nav-blocker-object">(g_sd.box);
                DC::Call<"disable-cover-aps-in-sphere">(LOCATOR::GET_LOCATOR_POSITION_PTR(loc), 1.5f);
                DC::Call<"set-symbol">(kLbSpawnerVar, h.spawner, kLockbox);
                const uint64_t regOurs = LockboxRegion(ours), regHost = LockboxRegion(h.spawner), ia = LbSym(kLbIaVar);
                if (ia && (regOurs || regHost)) DC::Call<"interactable-set-interaction-region">(ia, regHost);   // 0 = none (INFERRED default)
                g_sd.iaAt = g_clock + 0.25f;               // its interactable follows once the box's joints moved
            }
            if (g_sdLogs++ < 400) TO1_LOG("[supply-drop] drop %u: the host's is at %016llX (look %016llX), ours was at %016llX -> %s\n", g_sd.seq,
                static_cast<unsigned long long>(h.spawner), static_cast<unsigned long long>(h.look), static_cast<unsigned long long>(ours), what);
        }

        void MoveSupplyDropInteractable()                  // spawned at the box's 'interact joint (lambda B708)
        {
            g_sd.iaAt = -1.0f;
            const uint64_t ia = LbSym(kLbIaVar);
            if (!ia || !ENTITY::DOES_EXIST(ia) || !ENTITY::DOES_EXIST(g_sd.box)) return;
            const uintptr_t j = LOCATOR::GET_JOINT_LOCATOR(g_sd.box, SID("interact"));
            if (j && j != ~0ull) LOCATOR::SET_OBJECT_LOCATOR(ia, j);
        }

        // HUNTED drops at every third kill, but only if a spawner is off the LOCAL player's screen at that moment; if not, that PC waits
        // three more kills (its box came 17-20 s before or after the partner's). The client's count is held above 0 while it plays with a host:
        // the host's drop asks for ours. Alone again: back to the script's own count.
        void HoldHuntedDrop(bool client, uint16_t hostDrop)   // hostDrop: the host's newest one we have no box for, 0 = none
        {
            if (!ENTITY::DOES_EXIST(kSurvivalMgr)) return;
            const int kills = static_cast<int32_t>(DC::Call<"get-int32">(kKillsToDropVar, kSurvivalMgr));
            if (client && kills < 500) DC::Call<"set-int32">(kKillsToDropVar, 1000, kSurvivalMgr);
            else if (!client && kills > 3) DC::Call<"set-int32">(kKillsToDropVar, 3, kSurvivalMgr);
            if (!client || !hostDrop || hostDrop == g_sd.asked) return;   // one call per drop: while the clock is held several would each bring a box
            // only a waiting script is asked: one that still starts has no list of places, and a box being opened puts its loot down ~0.6 s after
            // the button, right after 'unopened goes to 0: a 'go in between would lose it
            const StringId64 st = static_cast<StringId64>(DC::Call<"get-script-state">(kLockbox));
            const bool waits = st == SID("wait-for-spawn") || st == SID("wait-for-loot") || (st == SID("opened-lockbox") && !(DC::Call<"get-boolean">(kLbUnopenedVar, kLockbox) & 1));
            if (!waits || TIME::IS_GAME_PAUSED() || !ENTITY::DOES_EXIST(SID("player"))) g_sd.askAt = g_clock + 1.0f;
            if (g_clock < g_sd.askAt) return;
            g_sd.asked = hostDrop;
            DC::Call<"send-event">(SID("spawn-lockbox"), kLockbox);
            if (g_sdLogs++ < 400) TO1_LOG("[supply-drop] HUNTED: the host has a drop, ours is called\n");
        }

        void TickSupplyDrop()                              // main thread, 4 Hz; solo: logs our drops only
        {
            if (g_clock < g_sdNext) return;
            g_sdNext = g_clock + 0.25f;
            const bool linked = net::session::IsConnected(), host = linked && net::session::IsHost();
            const uint32_t epoch = linked ? coop::enemies::EncounterEpoch() : 0;
            if (epoch != g_sd.epoch) { g_sd = SupplyDropState{}; g_sd.epoch = epoch; }
            if ((linked && !epoch) || !coop::InNoReturn() || coop::InNoReturnHub() || !ENTITY::DOES_EXIST(kLockbox)) return;
            if (g_sd.iaAt >= 0.0f && g_clock >= g_sd.iaAt) MoveSupplyDropInteractable();
            if (linked && !host) {                         // SHARED LOOT: the box we just opened puts its loot down 0.6 s after the button
                const uint64_t ob = LbSym(0xF8B68A85006971C4ull);
                if (ob && ob != g_sd.opened && ENTITY::DOES_EXIST(ob)) {
                    g_sd.opened = ob;
                    const Vector3 o = LOCATOR::GET_TRANSFORM(ob).Position;
                    loot::NoteContainerOpen(o.x, o.y, o.z);
                }
            }
            const uint64_t box = LbSym(kLbBoxVar);
            if (box && box != g_sd.box && ENTITY::DOES_EXIST(box)) {   // a new drop: every one is a new spawn
                g_sd.box = box; ++g_sd.seq; g_sd.aligned = !linked || host; g_sd.waitLogged = false; g_sd.seenAt = g_clock;
                CoopSupplyDropEvent e{};
                e.encEpoch = epoch; e.seq = g_sd.seq; e.spawner = LbSym(kLbSpawnerVar); e.look = LbSym(kLbLookVar);
                const uint64_t alt = DC::Call<"get-boolean">(kLbAltVar, kLockbox);
                e.alt = (alt != ~0ull && (alt & 1)) ? 1 : 0;
                const bool sent = host && CoopSupplyDropOk(e);
                if (sent) { net::session::SendEvent(NEVT_COOP_SUPPLYDROP, e); g_sd.last = e; g_sd.askAt = g_clock + 10.0f; }
                if (g_sdLogs++ < 400) TO1_LOG("[supply-drop] drop %u at %016llX (look %016llX)%s\n", g_sd.seq,
                    static_cast<unsigned long long>(e.spawner), static_cast<unsigned long long>(e.look), sent ? ", told the partner" : "");
            }
            // HUNTED: told again every 10 s, like the doors: a partner who loads the level later gets this box too (known there: ignored)
            if (g_sd.last.seq && g_clock >= g_sd.askAt && ENTITY::DOES_EXIST(kSurvivalMgr)) { g_sd.askAt = g_clock + 10.0f; net::session::SendEvent(NEVT_COOP_SUPPLYDROP, g_sd.last); }
            int best = -1;
            for (int i = 0; i < 8; ++i)
                if (g_sdRx[i].encEpoch == epoch && (best < 0 || g_sdRx[i].seq > g_sdRx[best].seq)) best = i;
            HoldHuntedDrop(linked && !host, best >= 0 && g_sd.aligned ? g_sdRx[best].seq : 0);
            if (g_sd.aligned) return;
            // each PC's script drops on its own, so our box #N can come after the host's #N+1 (18:15:47.22 vs .29) and #N went to a spot
            // the host had looted. Pair with the host's newest drop not paired yet (its live box: it drops again only once its box is open),
            // 1 s after ours so the host's drop for the same wave can land (at once when it is here: the one we asked for, or one that
            // came less than 5 s before ours); a box we opened already stays.
            if (g_clock - g_sd.seenAt < 1.0f && (best < 0 || (g_sdRx[best].seq != g_sd.asked && g_sd.seenAt - g_sdRxAt > 5.0f))) return;
            if (best >= 0) {
                g_sd.aligned = true;
                const uint64_t unopened = DC::Call<"get-boolean">(kLbUnopenedVar, kLockbox);
                if (unopened != ~0ull && !(unopened & 1)) {
                    if (LbSym(kLbSpawnerVar) == g_sdRx[best].spawner) ConsumeSupplyDrops(g_sdRx, epoch, g_sd.paired = g_sdRx[best].seq);   // the link came back: this very box, no second one
                    if (g_sdLogs++ < 400) TO1_LOG("[supply-drop] drop %u was already opened here: it stays\n", g_sd.seq);
                    return;
                }
                const CoopSupplyDropEvent h = g_sdRx[best];
                g_sd.paired = h.seq;
                ConsumeSupplyDrops(g_sdRx, epoch, h.seq);
                AlignSupplyDrop(h);
            }
            else if (!g_sd.waitLogged && g_clock - g_sd.seenAt > 10.0f) {
                g_sd.waitLogged = true;
                if (g_sdLogs++ < 400) TO1_LOG("[supply-drop] drop %u: the host never named one for it in 10 s, it stays where it is\n", g_sd.seq);
            }
        }
    }

    void Reset()
    {
        g_waitingDoors.clear(); g_received.clear(); g_lateKey=0;
        g_sd = SupplyDropState{}; for (CoopSupplyDropEvent& r : g_sdRx) r = CoopSupplyDropEvent{};
        g_pendingDoors.clear(); g_appliedDoors.clear();
        g_wasPlaced = false;
        g_tracks.clear(); g_objMirror.clear(); g_objs.clear(); g_pendingObjs.clear(); g_appliedObjs.clear();
        g_hazRemote.clear(); g_hazArmed.store(false);
        for (const ProxyMine& m : g_proxies) if (!m.done) KillMine(m.h);   // never left behind (without a copy their blast is real)
        g_proxies.clear(); g_ownMines.clear(); g_proxyLive.store(false);
        for (int i = 0; i < kMaxMines; ++i) { g_mineOwnPid[i].store(0, std::memory_order_relaxed); g_mineProxyPid[i].store(0, std::memory_order_relaxed); }
        for (int i = 0; i < kWatch; ++i) { g_watch[i].store(0, std::memory_order_relaxed); g_watchAt[i] = 0.0f; }
        std::lock_guard<std::mutex> lk(g_reqLock);
        g_doors.clear(); g_remoteDoors.clear();            // locked against hk_DoorOpen
        g_animReq.clear(); g_doorReq.clear();
        g_hazReq.clear();
        g_minePlantReq.clear(); g_mineBoomReq.clear();
        // g_breakables stays: this runs when our player first stands in a new map, after its panes were created
        g_glassReq.clear();
    }

    void Tick(float dt)
    {
        if (!(dt > 0.0f) || dt > 1.0f) return;
        g_clock += dt;
        TickSupplyDrop();                                  // solo too (logs our drops)
        if (!net::session::IsConnected()) return;
        // Discard queued hook work before it can be stamped with the next encounter's epoch.
        if (g_hazArmed.load(std::memory_order_relaxed) && !ActiveEncounter()) Reset();
        ResetLateListsOnNewLevel();
        if (!ENTITY::DOES_EXIST(SID("player")) || (DoorWorld() == 2 && !enemies::EncounterEpoch())) return;
        for (auto it=g_waitingDoors.begin(); it!=g_waitingDoors.end();) {
            if (!ENTITY::DOES_EXIST(it->doorSid)) { ++it; continue; }
            OpenDoorHere(*it);
            it=g_waitingDoors.erase(it);
        }
        TickWorldObjects();
        TickChainPoles();
        TickDoorOpeners();
        TickHazards();
        TickTrapMines();
        TickGlass();

        if (net::session::IsHost()) {
            if (g_clock >= g_nextLateSend) { g_nextLateSend = g_clock + 10.0f; SendLateJoinLists(); }
        }
        else ApplyLateJoin();
    }

    void OnDoors(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        if (senderSlot!=0 || net::session::IsHost() || !data || size<6 || size>sizeof(CoopDoorList)) return;
        CoopDoorList l{};
        memcpy(&l, data, size);
        const auto world=DoorWorld();
        if (!DoorListMatches(l,size,world,world==2 ? coop::enemies::EncounterEpoch() : 0)) return;
        ResetLateListsOnNewLevel();
        for (uint8_t i = 0; i < l.count; ++i) {
            const DoorOpenEvent& d=l.doors[i];
            if (!d.doorSid) continue;
            bool known = false;
            for (const DoorOpenEvent& p : g_pendingDoors) known |= (p.doorSid == d.doorSid);
            if (!known && g_pendingDoors.size() < 512) g_pendingDoors.push_back(d);
        }
    }

    void ReceiveDoor(const DoorOpenEvent& e)
    {
        if (!e.doorSid || e.doorSid==~0ull || !net::session::IsConnected()) return;
        if (DoorWorld() == 2 && !enemies::EncounterEpoch()) return;
        ResetLateListsOnNewLevel();
        NoteDoorOpened(e);
        const auto it=std::find_if(g_waitingDoors.begin(),g_waitingDoors.end(),
            [&](const DoorOpenEvent& old){ return old.doorSid==e.doorSid; });
        if (ENTITY::DOES_EXIST(e.doorSid)) {
            if (it!=g_waitingDoors.end()) g_waitingDoors.erase(it);
            OpenDoorHere(e);
        } else if (it!=g_waitingDoors.end()) *it=e;
        else if (g_waitingDoors.size()<128) g_waitingDoors.push_back(e);
    }

    void NoteDoorOpened(const DoorOpenEvent& e)
    {
        if (!e.doorSid) return;
        std::lock_guard<std::mutex> lk(g_reqLock);   // called from hk_DoorOpen
        if (!net::session::IsHost()) {               // open here already (TickDoorOpeners): the host's list must not start it again
            if (g_doorReq.size() < 16) g_doorReq.push_back({ e.doorSid, SID("player") });
            return;
        }
        for (const DoorOpenEvent& d : g_doors) if (d.doorSid == e.doorSid) return;
        if (g_doors.size() < 512) g_doors.push_back(e);
    }

    void MarkRemoteDoor(uint64_t doorSid)
    {
        {
            std::lock_guard<std::mutex> lk(g_reqLock);
            g_remoteDoors[doorSid] = GetTickCount64();
        }
        g_appliedDoors.insert(doorSid);   // opened live = applied (the host's next late list opened it a 2nd time)
    }

    bool IsRecentRemoteDoor(uint64_t doorSid)
    {
        std::lock_guard<std::mutex> lk(g_reqLock);   // called from hk_DoorOpen
        auto it = g_remoteDoors.find(doorSid);
        return it != g_remoteDoors.end() && GetTickCount64() - it->second < 3000;
    }

    // ------------------------------------------------------------------------------------------------------
    void InstallHooks()
    {
        static bool s_done = false;
        if (s_done) return;
        s_done = true;
        uint8_t b[16] = {};
        if (SafeRW(g_base + kRvaAnimateNative, b, sizeof kAnimateSig, false) && memcmp(b, kAnimateSig, sizeof kAnimateSig) == 0)
            g_hkAnimate = safetyhook::create_inline(reinterpret_cast<void*>(g_base + kRvaAnimateNative), reinterpret_cast<void*>(hk_Animate));
        to1log::Hook("drawers and safes", static_cast<bool>(g_hkAnimate));
        if (SafeRW(g_base + kRvaDoorOpenedSite, b, sizeof kDoorOpenedSig, false) && memcmp(b, kDoorOpenedSig, sizeof kDoorOpenedSig) == 0)
            g_hkDoorOpened = safetyhook::create_mid(reinterpret_cast<void*>(g_base + kRvaDoorOpenedSite), hk_DoorOpened);
        to1log::Hook("doors opened by enemies", static_cast<bool>(g_hkDoorOpened));
        // tripwire Detonate + Explosion_Spawn (retail 1.6.0 prologues checked first)
        if (SafeRW(g_base + kRvaTripDetonate, b, sizeof kTripDetonateSig, false) && memcmp(b, kTripDetonateSig, sizeof kTripDetonateSig) == 0) {
            uint8_t e[sizeof kExplosionSpawnSig] = {};
            if (SafeRW(g_base + kRvaExplosionSpawn, e, sizeof e, false) && memcmp(e, kExplosionSpawnSig, sizeof e) == 0) {
                g_hkTripDetonate = safetyhook::create_inline(reinterpret_cast<void*>(g_base + kRvaTripDetonate), reinterpret_cast<void*>(hk_TripDetonate));
                g_hkExplosionSpawn = safetyhook::create_inline(reinterpret_cast<void*>(g_base + kRvaExplosionSpawn), reinterpret_cast<void*>(hk_ExplosionSpawn));
            }
        }
        to1log::Hook("traps and explosions", g_hkTripDetonate && g_hkExplosionSpawn);
        // trap mine Plant + throwable Explode (retail 1.6.0 prologues checked first)
        if (SafeRW(g_base + kRvaTrapPlant, b, sizeof kTrapPlantSig, false) && memcmp(b, kTrapPlantSig, sizeof kTrapPlantSig) == 0) {
            uint8_t x[sizeof kThrowableExplodeSig] = {};
            if (SafeRW(g_base + kRvaThrowableExplode, x, sizeof x, false) && memcmp(x, kThrowableExplodeSig, sizeof x) == 0) {
                g_hkTrapPlant = safetyhook::create_inline(reinterpret_cast<void*>(g_base + kRvaTrapPlant), reinterpret_cast<void*>(hk_TrapPlant));
                g_hkThrowableExplode = safetyhook::create_inline(reinterpret_cast<void*>(g_base + kRvaThrowableExplode), reinterpret_cast<void*>(hk_ThrowableExplode));
            }
        }
        to1log::Hook("trap mines", g_hkTrapPlant && g_hkThrowableExplode);
        // BodyBreak + the three functions the receiver calls (retail 1.6.0 prologues checked first)
        {
            uint8_t c[sizeof kBreakCtxInitSig] = {}, l[sizeof kPhysLockSig] = {}, u[sizeof kPhysUnlockSig] = {};
            if (SafeRW(g_base + kRvaBodyBreak, b, sizeof kBodyBreakSig, false) && memcmp(b, kBodyBreakSig, sizeof kBodyBreakSig) == 0
                && SafeRW(g_base + kRvaBreakCtxInit, c, sizeof c, false) && memcmp(c, kBreakCtxInitSig, sizeof c) == 0
                && SafeRW(g_base + kRvaPhysLock, l, sizeof l, false) && memcmp(l, kPhysLockSig, sizeof l) == 0
                && SafeRW(g_base + kRvaPhysUnlock, u, sizeof u, false) && memcmp(u, kPhysUnlockSig, sizeof u) == 0)
                g_hkBodyBreak = safetyhook::create_inline(reinterpret_cast<void*>(g_base + kRvaBodyBreak), reinterpret_cast<void*>(hk_BodyBreak));
            if (g_hkBodyBreak && SafeRW(g_base + kRvaBreakableInit, b, sizeof kBreakableInitSig, false) && memcmp(b, kBreakableInitSig, sizeof kBreakableInitSig) == 0)
                g_hkBreakableInit = safetyhook::create_inline(reinterpret_cast<void*>(g_base + kRvaBreakableInit), reinterpret_cast<void*>(hk_BreakableInit));
        }
        to1log::Hook("breaking glass", static_cast<bool>(g_hkBodyBreak));
        to1log::Hook("glass owners", static_cast<bool>(g_hkBreakableInit));
    }

    void OnWorldObj(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        if (!data || size < 5 || size > sizeof(CoopWorldObjList) || !net::session::IsConnected() ||
            !coop::InNoReturn() || coop::InNoReturnHub()) return;
        CoopWorldObjList list{};
        memcpy(&list,data,size);
        const int n=list.count;
        if (!SameWorld(list.encEpoch,enemies::EncounterEpoch(),true) ||
            n < 1 || n > kCoopWorldObjPerEvent || size != CoopWorldObjWireSize(n)) return;
        ResetLateListsOnNewLevel();
        for (int i = 0; i < n; ++i) {
            const CoopWorldObjAnim& a=list.items[i];
            if (!ObjPacketOk(a) || !a.revision) continue;
            if (a.flags & kCoopWorldObjList) {             // the host's list: applied once placed (ApplyLateJoin)
                bool known = false;
                if (senderSlot!=0 || net::session::IsHost() || !(a.flags & kCoopWorldObjFinal)) continue;
                for (CoopWorldObjAnim& p : g_pendingObjs) if (p.obj == a.obj) { p = a; known = true; }
                if (!known && g_pendingObjs.size() < 128) g_pendingObjs.push_back(a);
                continue;
            }
            // A late resend cannot rewind a completed animation or replace a newer host snapshot.
            if (g_received.size()>=256 && !g_received.count(a.obj)) continue;
            if (!g_received[a.obj].Accept(a.seq,a.revision,(a.flags & kCoopWorldObjFinal)!=0)) continue;
            NoteObjState(a);                               // host: the guest's object too, for the list
            if (!ENTITY::DOES_EXIST(a.obj)) continue;
            if (std::any_of(g_tracks.begin(), g_tracks.end(), [&](const ObjTrack& t) { return t.obj == a.obj; })) continue;   // we use it ourselves
            auto m = g_objMirror.find(a.obj);
            const bool restart = m == g_objMirror.end() || m->second.seq != a.seq || m->second.anim != a.anim;
            if (!restart && !(a.flags & kCoopWorldObjFinal)) {
                const float mine = floatFromUint64(DC::Call<"get-animation-phase">(a.obj, 0ull, a.anim));
                if (std::isfinite(mine) && std::fabs(mine - a.phase) <= 0.1f) { m->second.at = g_clock; continue; }
            }
            PlayObjHere(a, restart);
            if (a.flags & kCoopWorldObjFinal) g_appliedObjs.insert(a.obj);
        }
    }

    bool IsMirroredObject(uint64_t sid)
    {
        auto it = g_objMirror.find(sid);
        return it != g_objMirror.end() && g_clock - it->second.at < 5.0f;
    }

    // the partner's tripwire / barrel went off, or an ownerless blast happened there
    void OnHazard(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        (void)senderSlot;
        if (!data || size < sizeof(CoopHazardEvent)) return;
        CoopHazardEvent e{};
        memcpy(&e, data, sizeof e);
        if (!CoopHazardOk(e) || e.encEpoch != coop::enemies::EncounterEpoch() || !ActiveEncounter()) return;
        if (e.kind == kCoopHazardFx) {
            PlayHazardFx(e);
            if (SpawnHazardCloud(e) && g_hazCloudLogs < 20)          // its gas cloud too (pustule rain)
                TO1_LOG("[hazard] partner's ownerless blast %016llX left a gas cloud: spawned here at %.1f %.1f %.1f #%d\n", static_cast<unsigned long long>(e.def), e.pos[0], e.pos[1], e.pos[2], ++g_hazCloudLogs);
            return;
        }
        const bool host = net::session::IsHost();
        const uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(e.obj));
        float here[3] = {};
        const char* what = "not found here";
        if (o && FramePos(o + 0x100, here)) {
            const float dx = here[0] - e.pos[0], dy = here[1] - e.pos[1], dz = here[2] - e.pos[2];
            if (dx * dx + dy * dy + dz * dz > 9.0f) what = "same name, more than 3 m away: not ours";
            else if (e.kind == kCoopHazardTripwire) {
                if (Rd<uintptr_t>(o) != g_base + kRvaTripWireVtbl) what = "not a tripwire here";
                else if (Rd<uint8_t>(o + 0x61A) || Rd<uint8_t>(o + 0x618)) what = "already went off here";
                else {
                    g_hazRemote[e.obj] = g_clock;
                    if (!host) Wr<uint8_t>(o + 0x619, 1);         // client: silent (the host's blast hurts us through our copy)
                    TriggerTripWire(o);                           // detonates in its next update
                    if (!host) PlayHazardFx(e);
                    what = host ? "set off here (real blast)" : "set off here silently + effects";
                }
            }
            else if (!IsBreakable(o)) what = "not a breakable here";
            else if (Rd<uint8_t>(o + 0x640) & 1) what = "already collapsed here";
            else {
                g_hazRemote[e.obj] = g_clock;
                KillProcess(o);                                   // shortcut: removed, not collapsed (no debris); first, so our blast cannot collapse it again
                if (host && ExplosionDef(e.def)) {                // the script's call (spawn-explosion(pos, def, 0, 0, -1, 0, 'self, 0, 0)), 'self gone -> ownerless
                    t_ourHazard = true;
                    DC::Call<"spawn-explosion">(MEMORY::ALLOC_VECTOR({ here[0], here[1], here[2] }), e.def, 0ull, 0ull, -1.0f, 0ull, 0ull, 0ull, 0ull);
                    t_ourHazard = false;
                }
                else PlayHazardFx(e);
                what = host ? "exploded here (real blast), intact barrel removed" : "intact barrel removed + effects";
            }
        }
        if (g_hazLogs < 400) TO1_LOG("[hazard] partner's %s %016llX went off: %s #%d\n", e.kind == kCoopHazardTripwire ? "tripwire" : "barrel",
            static_cast<unsigned long long>(e.obj), what, ++g_hazLogs);
    }

    // a body (window glass, ...) the partner broke: break ours of the same owner name + index with its hit
    void OnGlass(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        (void)senderSlot;
        if (!data || size < sizeof(CoopGlassEvent) || !g_hkBodyBreak) return;
        CoopGlassEvent e{};
        memcpy(&e, data, sizeof e);
        if (!CoopGlassOk(e) || e.encEpoch != coop::enemies::EncounterEpoch() || !ActiveEncounter() || !g_hazArmed.load(std::memory_order_relaxed)) return;
        uintptr_t o = static_cast<uintptr_t>(DcManager::LookupObject(e.obj));
        float here[3] = {};
        const char* what = "not found here";               // shortcut: not streamed in here / joined later = stays whole, no late-join list
        uint32_t fl = 0;                                   // our body's flags, for the log
        if (!o || !FramePos(o + 0x100, here) || (here[0] - e.objPos[0]) * (here[0] - e.objPos[0]) + (here[1] - e.objPos[1]) * (here[1] - e.objPos[1]) + (here[2] - e.objPos[2]) * (here[2] - e.objPos[2]) > 9.0f) {
            const uintptr_t at = GlassOwnerAt(e.objPos, e.body);
            if (at && FramePos(at + 0x100, here)) o = at;
        }
        if (o && FramePos(o + 0x100, here)) {
            const float dx = here[0] - e.objPos[0], dy = here[1] - e.objPos[1], dz = here[2] - e.objPos[2];
            const uintptr_t grp = Rd<uintptr_t>(o + 0x258);
            const uint32_t n = grp ? Rd<uint32_t>(grp + 0x14) : 0;
            const uintptr_t arr = grp ? Rd<uintptr_t>(grp + 0x60) : 0;
            const uintptr_t body = arr && e.body < n && n <= kCoopGlassMaxBodies ? arr + e.body * kCoopGlassBodyStride : 0;
            fl = body ? Rd<uint32_t>(body + 0xC8) : 0;
            if (!LevelGlassOwner(o)) what = "not a level breakable";
            else if (dx * dx + dy * dy + dz * dz > 9.0f) what = "same name, more than 3 m away: not ours";
            else if (!body) what = "no such body here";
            else if (fl & (1u << 20)) what = "already broken here";
            else if (!(fl & (1u << 19)) || (Rd<uint32_t>(body + 0x58) & 0x10000)) what = "not breakable here";
            else if (BreakBodyHere(body, e.hit)) what = "broken here too";
            else what = "engine refused";
        }
        if (g_glassRxLogs++ < 400) TO1_LOG("[glass] the partner broke part %u of %016llX: %s (%X)\n", e.body, static_cast<unsigned long long>(e.obj), what, fl);
    }

    bool InGlassReplay() { return t_ourGlass; }

    // the partner's trap mine (planted / went off / gone), or the partner set off our real one on its proxy
    void OnTrapMine(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        if (!data || size < sizeof(CoopTrapMineEvent) || senderSlot >= kMaxNetPlayers) return;
        CoopTrapMineEvent e{};
        memcpy(&e, data, sizeof e);
        if (!CoopTrapMineOk(e) || e.encEpoch != coop::enemies::EncounterEpoch() || !ActiveEncounter() || !g_hazArmed.load(std::memory_order_relaxed)) return;
        if (e.op == kCoopTrapMineTrigger) {                       // our own mine, set off on the partner's proxy
            for (OwnMine& m : g_ownMines) {
                if (m.id != e.mineId) continue;
                const bool set = SetOffMine(MineProc(m.h));
                if (g_mineLogs < 400) TO1_LOG("[trapmine] our mine %u: partner's proxy went off -> %s #%d\n", m.id, set ? "set off here (real blast)" : "already going off", ++g_mineLogs);
                break;
            }
            return;
        }
        if (e.op == kCoopTrapMineTaken) {                         // our own mine, picked up on the partner's proxy
            for (auto it = g_ownMines.begin(); it != g_ownMines.end(); ++it) {
                if (it->id != e.mineId) continue;
                KillMine(it->h);
                if (g_mineLogs < 400) TO1_LOG("[trapmine] our mine %u: the partner picked it up #%d\n", it->id, ++g_mineLogs);
                MinePid(g_mineOwnPid, it->h.pid, 0);
                g_ownMines.erase(it);
                break;
            }
            return;
        }
        ProxyMine* m = nullptr;
        for (ProxyMine& x : g_proxies) if (x.slot == senderSlot && x.id == e.mineId) m = &x;
        if (e.op == kCoopTrapMinePlant) {
            if (m || g_proxies.size() >= 2 * kMaxMines) return;  // resent / late after its blast (tombstone)
            ProxyMine n;
            n.slot = senderSlot; n.id = e.mineId; n.bullet = e.bullet; n.expl = e.expl; n.at = g_clock;
            memcpy(n.pos, e.pos, sizeof n.pos); memcpy(n.rot, e.rot, sizeof n.rot);
            g_proxies.push_back(n);
            TrySpawnProxy(g_proxies.back());
            return;
        }
        if (m && m->done) return;
        const uintptr_t p = m ? MineProc(m->h) : 0;
        if (e.op == kCoopTrapMineBoom) {
            // its own harmless blast at its next update; a fuse an enemy started here already ends now too (it blew up 0.45 s late)
            if (p) { m->trigSent = m->fuse = true; if (!SetOffMine(p)) Wr<int64_t>(p + 0x1670, 0); }
            else if (e.expl) PlayHazardFx(CoopHazardEvent{ e.encEpoch, kCoopHazardFx, 0, 0, e.expl, { e.pos[0], e.pos[1], e.pos[2] } });
            if (g_mineLogs < 400) TO1_LOG("[trapmine] partner's mine %u went off at %.2f %.2f %.2f -> %s #%d\n", e.mineId, e.pos[0], e.pos[1], e.pos[2],
                p ? "proxy goes off (harmless)" : "effects", ++g_mineLogs);
            if (p) return;                                        // the Explode hook retires it
        }
        else if (p) KillMine(m->h);                              // gone without a blast
        if (m) { MinePid(g_mineProxyPid, m->h.pid, 0); m->h = {}; m->done = true; m->at = g_clock; }
        else if (g_proxies.size() < 2 * kMaxMines) {             // before its plant event (events are not ordered): tombstone
            ProxyMine t;
            t.slot = senderSlot; t.id = e.mineId; t.done = true; t.at = g_clock;
            g_proxies.push_back(t);
        }
    }

    // the host's supply drop (its spawner + box look); our next box goes there (TickSupplyDrop,: newest unpaired)
    void OnSupplyDrop(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        (void)senderSlot;
        if (!data || size < sizeof(CoopSupplyDropEvent) || net::session::IsHost()) return;   // the host picks
        CoopSupplyDropEvent e{};
        memcpy(&e, data, sizeof e);
        if (!CoopSupplyDropOk(e) || !ActiveEncounter() || e.encEpoch != enemies::EncounterEpoch()) return;
        // `look` is the name of a spawner: only the three boxes the lockbox script itself drops (its lambdas A790, AD68). 0 = ours is moved.
        if (e.look != 0x292F39E81614105Cull && e.look != 0x4A875BC0E89304E8ull && e.look != 0x42CBA6C0E474F079ull) e.look = 0;
        if (g_sd.epoch == e.encEpoch && e.seq <= g_sd.paired) return;
        auto& pending = g_sdRx[(e.seq - 1) & 7];
        if (pending.encEpoch == e.encEpoch && pending.seq >= e.seq) return;
        pending = e;
        g_sdRxAt = g_clock;
    }
}
