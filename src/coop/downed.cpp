// Ported from Twelve Weeks (https://github.com/kelliex3/Twelve-Weeks, tools/ext/t2r-ext.c feature_downed / downed_set / revived_recv @ a3ed041).
// Copyright (C) Kellie and the Twelve Weeks contributors. GPL-3.0 with the attribution term in NOTICE.
// Modified for Psychies No Return Co-op on 2026-12-27: two players against No Return's enemies, the state rides in every State packet. Terms for the changes: NOTICE-PSYCHIES.
//
// DOWNED + REVIVE, the engine side of downed-rules.hpp. The health hook leaves 1 health after a killing hit and flips Up -> Down; everything else
// runs here once a frame. While down nothing hurts him and no enemy looks at him: only the clock, or both players down, ends it. A death that
// never passes the health hook (fall, drowning, kill volume) stays a death, and so does an enemy's grab or finisher on a standing player.
#include "coop/downed.hpp"
#include "coop/callouts.hpp"
#include "coop/coop.hpp"
#include "coop/downed-anims.hpp"            // YawOf
#include "coop/enemysync.hpp"
#include "coop/lobbylink.hpp"
#include "coop/nrdeath.hpp"

#include "engine/script.hpp"
#include "net-player.hpp"
#include "net-session.hpp"
#include "safe-mem.hpp"
#include "log.hpp"

#include <algorithm>
#include <atomic>
#include <cmath>

namespace coop::downed {
    namespace {
        constexpr StringId64 kPlayer = SID("player");
        constexpr StringId64 kTlEnt = 0x944B30354F09499Full;       // ss-modifier-time-limit's entity
        constexpr StringId64 kTlFailed = 0xD6907D5291D840ADull;    // its 'failed-encounter?: the time is up, its 1000 damage follows

        // the attack that is being dealt to us right now: AttackInfo's kind in the low byte, then
        constexpr uint32_t kBusy = 0x100, kFinisher = 0x200;

        // everything the health hook reads or writes, on any thread
        struct Hook {
            std::atomic<State>    state{ State::Up };       // the hook itself flips Up -> Down: two hits on two threads can't both pass
            std::atomic<bool>     canDown{ false };
            std::atomic<bool>     grab{ false };            // an enemy's grab or finisher has us
            std::atomic<uint32_t> attack{ 0 }, last{ 0 };   // last: the newest hit, for the log
            std::atomic<bool>     hurt{ false };
        } g_hook;

        Rules    g_rules;
        Partner  g_partner;
        Victim   g_victim;
        Reviver  g_reviver;
        State    g_was = State::Up;                 // what the engine was last set to
        bool     g_here = false, g_in = false;      // in an encounter's level / the encounter runs
        bool     g_canStart = false, g_motion = false, g_floor = false;
        StringId64 g_copy = 0, g_canPull = 0;
        float    g_pullWait = 0.0f;                 // our pull still plays
        std::atomic<State> g_hisSeen{ State::Up };  // PartnerState(), any thread
        uint8_t  g_hisNumber = 0;
        State    g_hisWas = State::Away;
        bool     g_hisLow = false;                  // he crouches or lies
        float    g_out = 0.0f;                      // the engine says for this long that no encounter runs
        nrdeath::KillRetry g_retry;

        const char* Name(State s) { static const char* const k[] = { "away", "up", "down", "dead" }; return k[static_cast<int>(s) & 3]; }
        const char* Name(Why w)
        {
            static const char* const k[] = { "-", "revived", "encounter won", "boss cinematic", "partner gone", "bled out", "both down", "killed" };
            return k[static_cast<int>(w)];
        }

        float DistTo(StringId64 who)
        {
            if (!who) return 1.0e9f;
            const float d = LOCATOR::GET_TRANSFORM(kPlayer).Position.distance(LOCATOR::GET_TRANSFORM(who).Position);
            return std::isfinite(d) ? d : 1.0e9f;
        }

        void SetFloor(bool on)                      // the engine's own floor of 1 health
        {
            if (g_floor == on) return;
            g_floor = on;
            if (ENTITY::DOES_EXIST(kPlayer)) DC::Call<"character-set-invincibility">(kPlayer, on ? 1ull : 0ull, 0ull);
        }

        void ReviveHealth() { PLAYER::SET_HEALTH((std::max)(static_cast<int>(floatFromUint64(DC::Call<"get-object-max-health">(kPlayer)) * kReviveHealth + 0.5f), PLAYER::GET_HEALTH())); }

        void Leave()
        {
            if (g_victim.state != State::Up) TO1_LOG("[downed] reset (we were %s)\n", Name(g_victim.state));
            SetFloor(false);
            if (g_victim.state == State::Down && ENTITY::DOES_EXIST(kPlayer)) ReviveHealth();     // co-op ends while we lie (F6): not back into the fight with 1 health
            if (g_motion) anim::ReviveEnd(false);
            anim::Reset();
            ui::Reset();
            coop::enemies::TickDownedIgnore(false, false);
            g_victim.NewEncounter();
            g_reviver = {}; g_partner = {}; g_retry = {}; g_rules = {};
            g_was = State::Up; g_hisWas = State::Away; g_copy = g_canPull = 0; g_pullWait = 0.0f;
            g_here = g_in = g_canStart = g_motion = false;
            g_hook.canDown = g_hook.grab = g_hook.hurt = false;
            g_hook.state = State::Up;
            g_hisSeen = State::Up;
        }

        void ReadPartner(float dt)
        {
            Partner p;
            p.silence = 1.0e9f;
            g_copy = 0;
            for (NetPlayer& r : NetPlayers::Remotes()) {
                if (r.hasState) { p.s = r.State().down; g_hisLow = r.State().isCrouched || r.State().isProne; }
                p.silence = r.SecondsSinceLastPacket(net::session::Now());
                if (r.spawned && r.npcSid && ENTITY::DOES_EXIST(r.npcSid)) g_copy = r.npcSid;
                break;
            }
            g_partner = p;
            const State is = p.Is();
            if (is != g_hisWas || (is == State::Down && p.s.number != g_hisNumber))
                TO1_LOG("[downed] the partner is %s (down %u, %u s left)\n", Name(is), p.s.number, p.s.secondsLeft);
            g_hisWas = is; g_hisNumber = p.s.number;
            g_hisSeen = is == State::Away ? State::Up : is;
        }

        // the engine follows g_victim.state, whatever changed it
        void Follow(bool ours, bool low)
        {
            const State s = g_victim.state;
            if (s == g_was) return;
            const State was = g_was;
            g_was = s;
            g_hook.state = s;
            const uint32_t hit = g_hook.last;
            if (s == State::Down) {
                SetFloor(true);
                DC::Call<"holster-player-weapon-instantly">(0.0f, 0ull);
                anim::OnDown();
                TO1_LOG("[downed] we are down (hit kind %u flags %X): %.1f s, down %u of this encounter (limit %d, 0 = none), revived %u times\n",
                    hit & 0xFF, hit >> 8, g_victim.whole, g_victim.downs, g_rules.maxDowns, g_victim.revives);
                return;
            }
            SetFloor(false);
            if (s == State::Up) {
                ReviveHealth();
                if (g_victim.why == Why::Cinematic) anim::Reset();     // it animates the body itself
                else anim::OnUp(low);
                TO1_LOG("[downed] we are up (%s), %.1f s were left, health %d\n", Name(g_victim.why), g_victim.left, PLAYER::GET_HEALTH());
                return;
            }
            anim::OnDead();
            if (ours) { DC::Call<"kill-player">(); g_retry.Arm(); }
            TO1_LOG("[downed] we are dead (%s) while %s, last hit kind %u flags %X | could go down %d: partner %s, silent %.1f s, %u downs, clock %.0f s\n", Name(g_victim.why),
                Name(was), hit & 0xFF, hit >> 8, g_hook.canDown.load() ? 1 : 0, Name(g_partner.Is()), g_partner.silence, g_victim.downs, g_rules.bleed);
        }

        // down: nothing but the camera and the pause menu
        void TickLocks(float dt)
        {
            DC::Call<"player-disable-unholstering">();
            DC::Call<"player-no-edge-fall">();
            DC::Call<"joypad-disable-all-commands-except">(SID("camera"), SID("pause"));
            anim::TickDown(dt, g_victim.Held(g_partner) ? g_partner.s.progress / 100.0f : 0.0f);
        }

        // one log line per grab of his: how near we came, how we stood then (degrees: 0 = straight behind, 0 = looking at it), and what kept the button away
        struct Near { StringId64 foe = 0; float r = 0.0f, height = 0.0f, behind = 0.0f, face = 0.0f, secs = 0.0f, busy = 0.0f, shown = 0.0f; bool pressed = false; };
        Near g_near;
        void EndNear()
        {
            if (g_near.foe)
                TO1_LOG("[pull] he was held for %.1f s by %016llX: nearest %.1f m (height %.1f, %.0f deg off behind it, %.0f deg off looking at it), we were busy %.1f s, button %.1f s, pressed %d\n",
                    g_near.secs, static_cast<unsigned long long>(g_near.foe), g_near.r, g_near.height, g_near.behind, g_near.face, g_near.busy, g_near.shown, g_near.pressed ? 1 : 0);
            g_near = {};
        }

        // he is in a grab he can still win and we stand behind or beside that enemy: one press pulls it off him
        void TickPull(float dt, bool canAct)
        {
            g_pullWait = (std::max)(0.0f, g_pullWait - dt);
            g_canPull = 0;
            const StringId64 foe = coop::enemies::PullTarget();
            if (foe != g_near.foe) EndNear();
            if (!foe) return;
            const Transform e = LOCATOR::GET_TRANSFORM(foe), me = LOCATOR::GET_TRANSFORM(kPlayer);
            const auto yaw = [](const Transform& t) { return anim::YawOf(t.Rotation.x, t.Rotation.y, t.Rotation.z, t.Rotation.w); };
            const float dx = me.Position.x - e.Position.x, dz = me.Position.z - e.Position.z;
            const float dy = me.Position.y - e.Position.y, r = std::sqrt(dx * dx + dz * dz);
            if (!g_near.foe || r < g_near.r) {
                const auto off = [&](float y) { return r > 0.01f ? std::acos(std::clamp(-(std::sin(y) * dx + std::cos(y) * dz) / r, -1.0f, 1.0f)) * 57.3f : 0.0f; };
                g_near.foe = foe; g_near.r = r; g_near.height = dy; g_near.behind = off(yaw(e)); g_near.face = off(yaw(me));
            }
            g_near.secs += dt;
            if (!canAct || g_motion || g_pullWait > 0.0f || anim::Busy()) { g_near.busy += dt; return; }
            if (!CanPull(dx, dy, dz, yaw(e), yaw(me))) return;
            g_near.shown += dt;
            if (!ui::PullPressed()) { g_canPull = foe; return; }
            g_near.pressed = true;
            float left = 0.0f;
            const uint32_t save = anim::Pull(foe, CanSave(dx, dz, yaw(e)), left);
            coop::enemies::AskPull(foe, save, left);
            g_pullWait = kPullAgain;
        }

        void TickHold()
        {
            const bool holding = g_reviver.number && !g_reviver.done;
            if (holding != g_motion) {
                g_motion = holding;
                if (holding) anim::ReviveBegin();
                else {
                    anim::ReviveEnd(g_reviver.done);
                    if (g_reviver.done) coop::callouts::ReviveLift();
                }
                TO1_LOG("[revive] %s (his down %u, %.1f m)\n", holding ? "we hold him" : g_reviver.done ? "our hold is COMPLETE" : "our hold ended early",
                    g_partner.s.number, DistTo(g_copy));
            }
            if (!holding) return;
            DC::Call<"joypad-disable-all-commands-except">(SID("camera"), SID("interact"), SID("interact-hold"), SID("pause"));
            anim::ReviveTick();
        }
    }

    // ------------------------------------------------------------------ any thread
    void NoteAttack(uint32_t kind, bool finisher)
    {
        g_hook.attack = (kind & 0xFF) | kBusy | (finisher ? kFinisher : 0);
    }
    void AttackDone() { g_hook.attack = 0; }

    HookAct HookHit(float amount, bool blast, bool bullet)
    {
        if (!(amount > 0.0f)) return HookAct::Through;
        g_hook.hurt = true;
        const uint32_t a = blast || bullet ? 0 : g_hook.attack.load();      // a bullet on another thread is no part of that attack
        const bool melee = !blast && !bullet && (!a || (a & 0xFF) == 1);    // the grab's own damage: a melee attack, or none named
        const HookAct act = HookPlan(g_hook.state, g_hook.canDown, (g_hook.grab && melee) || (a & kFinisher));
        g_hook.last = blast ? 2 : bullet ? 0 : a & kBusy ? a : 0xFF;
        return act;
    }

    bool HookCatch()
    {
        State s = State::Up;
        return g_hook.state.compare_exchange_strong(s, State::Down) || s == State::Down;    // Down: another thread's hit was first
    }

    void NoteHurt() { g_hook.hurt = true; }

    State SelfState() { return g_hook.state; }
    State PartnerState() { return g_hisSeen; }

    // ------------------------------------------------------------------ game thread
    float SelfLeft() { return g_victim.state == State::Down ? (std::max)(g_victim.left, 0.0f) : 0.0f; }
    float SelfShare() { return g_victim.whole > 0.0f ? SelfLeft() / g_victim.whole : 0.0f; }
    float SelfRevive() { return g_victim.state == State::Down && g_victim.Held(g_partner) ? (std::min)(g_partner.s.progress / 100.0f, 1.0f) : 0.0f; }
    float PartnerLeft() { return g_partner.Is() == State::Down ? g_partner.s.secondsLeft : 0.0f; }
    float PartnerShare() { return g_partner.Is() == State::Down ? g_partner.s.shareLeft / 255.0f : 0.0f; }
    float PartnerRevive() { return g_reviver.On(g_partner) ? (std::min)(g_reviver.Progress(), 1.0f) : 0.0f; }
    bool  Reviving() { return g_motion; }
    bool  CanStartRevive() { return g_canStart; }
    StringId64 PartnerCopy() { return g_copy; }
    StringId64 PullPrompt() { return g_canPull; }
    uint64_t EnemyMoveFlags()
    {
        const uint64_t atk = DC::Call<"character-in-melee-attack-as-defender?">(kPlayer) == 1 ? DC::Call<"get-current-melee-attack">(kPlayer) : 0;
        return DC::BoolResult(atk) ? Rd<uint64_t>(static_cast<uintptr_t>(atk) + 0x60) : 0;
    }
    CoopDownState LocalState() { return Fill(g_in, g_victim, g_reviver); }

    void Tick(float dt)
    {
        const bool player = ENTITY::DOES_EXIST(kPlayer);
        if (!player || !coop::InNoReturn() || coop::InNoReturnHub() || !coop::RunIsCoop()) {
            if (g_here) Leave();
            return;
        }
        g_here = true;
        const bool in = DC::BoolResult(DC::Call<"rogue-player-in-encounter?">());
        g_out = in ? 0.0f : g_out + (dt > 0.0f ? dt : 0.0f);
        g_in = in || (g_in && g_out < 0.5f);        // "no" for a frame must not stand us up or end a hold
        if (!(dt > 0.0f)) return;                   // a pause or the start line: a hold and the clock stand still, and the menu needs its buttons
        dt = (std::min)(dt, 0.25f);
        ReadPartner(dt);

        const bool over = coop::RunEnds(), won = !g_in || coop::enemies::EncounterDecided(), cinematic = coop::enemies::BossIgcActive();
        const bool dead = DC::BoolResult(DC::Call<"player-already-dead?">());
        if (cinematic && g_rules.bleed > 0.0f) DC::Call<"set-player-invincible">();      // nobody can go down in it

        // the host's row and the difficulty count until our first down; then this encounter keeps them
        if (g_victim.downs == 0 && coop::link::GetState() == coop::link::State::Up) {
            const Rules r = RulesFor(coop::link::BleedSeconds(), coop::link::CoopDifficulty());
            if (r.bleed != g_rules.bleed || r.maxDowns != g_rules.maxDowns)
                TO1_LOG("[downed] rules: %s, %.0f s, at most %d downs (0 = no limit)\n", r.bleed > 0.0f ? "ON" : "OFF", r.bleed, r.maxDowns);
            g_rules = r;
        }

        if (g_victim.state == State::Up && g_hook.state == State::Down) {
            if (!won && !cinematic) g_victim.GoDown(g_rules);
            else { g_hook.state = State::Up; ReviveHealth(); }                           // it began in the very frame of the hit: no fall
        }
        // an enemy's grab or finisher on us: while we stand, a melee hit in it is a real death. Not while we leave a grab the partner has ended
        const bool grab = KillMove(EnemyMoveFlags()) && !coop::enemies::JustPulledOff();
        const bool hurt = g_hook.hurt.exchange(false);

        const bool canAct = g_in && g_victim.state == State::Up && !dead && !over && !cinematic && DC::Call<"character-in-melee-attack?">(kPlayer) != 1;
        const float dist = DistTo(g_copy);
        g_reviver.Tick(dt, g_partner, canAct, dist, ui::ReviveHeld(), hurt);
        g_canStart = g_reviver.CanStart(g_partner, canAct, dist);
        TickPull(dt, canAct);
        if (g_canStart || g_reviver.number || g_canPull || g_pullWait > 0.0f || anim::Busy()) DC::Call<"disable-interactable-system">();   // the same button would start a safe or pick up a gun beside him

        Act act = g_victim.Tick(dt, Now{ over, dead, won, cinematic }, g_partner, g_reviver);
        if (g_victim.state == State::Down && !over && ENTITY::DOES_EXIST(kTlEnt) && DC::BoolResult(DC::Call<"get-boolean">(kTlFailed, kTlEnt)))
            act = g_victim.Die(Why::Killed);                                             // the time limit card: its damage is absorbed, the round is lost all the same
        Follow(act == Act::Die, g_victim.why == Why::Revived && g_hisLow);

        if (g_victim.state == State::Down && !over) TickLocks(dt);
        TickHold();
        if (!over && g_victim.state == State::Dead && g_retry.Poll(g_in, dead)) {
            TO1_LOG("[downed] kill-player again (%u frames left)\n", g_retry.remaining);
            if (g_retry.remaining) DC::Call<"kill-player">();
            else DC::Call<"broadcast-event">(SID("player-died"));                        // the run must end for both
        }
        coop::enemies::TickDownedIgnore(g_victim.state == State::Down, g_partner.Is() == State::Down);     // also when the run is lost: 4 s with live enemies follow

        g_hook.canDown = !over && !won && !cinematic && g_victim.CanGoDown(g_rules, g_partner, g_reviver);
        g_hook.grab = grab;
        anim::Tick(dt);
    }
}
