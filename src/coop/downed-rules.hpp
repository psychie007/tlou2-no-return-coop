#pragma once
// DOWNED + REVIVE: who goes down, how long he lasts, who gets him up. Pure rules, no engine and no net calls: psychies/tests/test_downed.cpp.
// Based on Twelve Weeks by Kellie - https://github.com/kelliex3/Twelve-Weeks (GPL-3.0, NOTICE): the bleed-out and its cut per revive,
// the 5 s hold, 40 % health, the ranges, tools/ext/t2r-ext.c feature_downed. Copyright (C) Kellie and the Twelve Weeks contributors.
// Modified for Psychies No Return Co-op on 2026-12-27: two players, enemies instead of players, the state rides in every State packet. Terms for the changes: NOTICE-PSYCHIES.
//
// The downed player's PC alone decides down / up / dead and runs the clock. The reviver's PC alone decides his hold. The host only sets the time.

#include <cmath>
#include <cstdint>
#include "net/protocol/net-protocol.hpp"

namespace coop::downed {
    enum class State : uint8_t { Away = 0, Up = 1, Down = 2, Dead = 3 };         // CoopDownState.state; Away = not in an encounter
    enum class Why : uint8_t { None, Revived, EncounterWon, Cinematic, PartnerGone, BledOut, BothDown, Killed };
    enum class Act : uint8_t { None, GetUp, Die };
    enum class HookAct : uint8_t { Through, Absorb, Catch };

    struct Rules { float bleed = 0.0f; int maxDowns = 0; };                      // bleed 0 = OFF; maxDowns per encounter, 0 = no limit
    constexpr Rules RulesFor(uint8_t seconds, uint8_t diff)                      // the host's row, CO-OP DIFFICULTY 0 NORMAL, 1 HARDER, 2 HARDEST
    {
        return { seconds * (diff >= 2 ? 2.0f / 3.0f : diff ? 0.8f : 1.0f), diff >= 2 ? 3 : 0 };
    }
    constexpr uint8_t kBleedDefault = 30;
    constexpr uint8_t NextBleed(uint8_t s) { return s < 20 ? 20 : s < 30 ? 30 : s < 45 ? 45 : s < 60 ? 60 : 0; }          // OFF > 20 > 30 > 45 > 60
    constexpr uint8_t CleanBleed(uint8_t s) { return s == 20 || s == 30 || s == 45 || s == 60 ? s : 0; }                  // from the other PC

    constexpr float kRange = 2.1213f, kKeepRange = 3.0f;    // start / keep a hold
    constexpr float kSlip = 1.0f;                // ... and he may slide this far from where we had him nearest: a strike shoved him up to 3.2 m
    constexpr float kReviveSeconds = 5.0f, kReviveHealth = 0.4f;
    constexpr float kSilent = 1.0f;              // no packet this long: the clock stands still
    constexpr float kNoHelp = 3.0f;              // no packet this long: he can't help any more (no new down, a hold ends)
    constexpr float kLineCut = 10.0f;            // silent this long: we get up, a bad line must not cost the run
    constexpr float kLeft = 2.0f;                // he left, lost his encounter or loads: known, so sooner
    constexpr float kBothDown = 1.0f;
    constexpr float kLate = 0.5f;                // a finished hold or a win on its way still counts when the clock shows 0

    // attack_def +0x60 (checked over all 1,217 melee attacks of the game): 2 grapple, 0x10 finisher. Never the macro at +0x10, plain strikes have it too.
    constexpr bool KillMove(uint64_t flags) { return (flags & 0x12) != 0; }

    // PULLING AN ENEMY OFF THE PARTNER. A grab he can still win: a grapple, no finisher, not won already (0x08000000: 77D513F986EAC2B4, BBF1EA22D682D7D1)
    constexpr bool Struggle(uint64_t flags) { return (flags & 2) && !(flags & 0x08000010); }
    constexpr float kPullRange = 2.0f, kPullHeight = 1.0f, kPullAgain = 1.2f;                       // the one who pulls
    constexpr float kPullHard = 0.25f, kPullStunTry = 0.6f, kPullBlock = 1.5f, kPullStun = 3.0f;    // the one who was held
    // (dx, dy, dz) = we minus the enemy, forward = (sin yaw, cos yaw): behind him or beside him, our body turned towards him (70 degrees: the clip turns us the rest). NaN = no
    inline bool CanPull(float dx, float dy, float dz, float foeYaw, float myYaw)
    {
        const float r = std::sqrt(dx * dx + dz * dz);
        return r <= kPullRange && std::fabs(dy) <= kPullHeight && std::sin(foeYaw) * dx + std::cos(foeYaw) * dz <= 0.34f * r
            && std::sin(myYaw) * dx + std::cos(myYaw) * dz <= -0.34f * r;
    }
    // the game's own rescue: as near and as straight behind him as its companions have to be (1.6 m, 55 degrees)
    inline bool CanSave(float dx, float dz, float foeYaw)
    {
        const float r = std::sqrt(dx * dx + dz * dz);
        return r <= 1.6f && -(std::sin(foeYaw) * dx + std::cos(foeYaw) * dz) >= 0.5736f * r;
    }

    // One hit on our player. Down: nothing hurts or finishes him, only the clock ends it. Up: a grab and a finisher (kill) stay a death as the game
    // plays it. Catch: the engine applies the hit with all its own rules (armor, scales, survive with one health) and only its
    // result under 1 health downs us.
    constexpr HookAct HookPlan(State self, bool canDown, bool kill)
    {
        return self == State::Down ? HookAct::Absorb : self == State::Up && canDown && !kill ? HookAct::Catch : HookAct::Through;
    }

    struct Partner {                             // what his newest packet says; a new connection starts with all zero
        CoopDownState s{};
        float silence = 0.0f;
        State Is() const { return static_cast<State>(s.state & 3); }
        bool  Here(float quiet = kSilent) const { return Is() != State::Away && silence <= quiet; }
    };

    struct Reviver {                             // our hold on him
        uint8_t number = 0;                      // the down we help with, 0 = no hold
        float   t = 0.0f, nearest = 0.0f;
        bool    done = false, release = false;   // release: the button must come up before the next hold

        bool On(const Partner& p) const { return number && p.Is() == State::Down && p.s.number == number; }
        bool Unanswered(const Partner& p) const { return done && On(p) && p.silence <= kNoHelp; }     // he stands in a moment
        bool CanStart(const Partner& p, bool canAct, float dist) const { return !number && canAct && p.Is() == State::Down && p.Here(kNoHelp) && dist <= kRange; }
        void Stop(bool button) { number = 0; t = 0.0f; done = false; release = button; }
        void Tick(float dt, const Partner& p, bool canAct, float dist, bool button, bool hit)
        {
            if (!button) release = false;
            if (number && !On(p)) Stop(button);                                  // he got up, died, or it is another down
            if (done) return;                                                    // said in every packet until he answers
            if (!number) {
                if (release || !button || hit || !CanStart(p, canAct, dist)) return;
                number = p.s.number;
                nearest = dist;
            }
            else if (!button || !canAct || hit || !p.Here(kNoHelp) || !(dist <= kKeepRange) || dist > nearest + kSlip) { Stop(button); return; }
            if (dist < nearest) nearest = dist;
            t += dt;
            if (t >= kReviveSeconds) { done = true; release = true; }
        }
        float   Progress() const { return done ? 1.0f : t / kReviveSeconds; }
        uint8_t Wire() const { return done ? 255 : number ? static_cast<uint8_t>(1 + 99 * Progress()) : 0; }
    };

    struct Now {
        bool runEnds;                            // this run is lost on this PC, our own player may stand on
        bool dead;                               // our player is really dead
        bool won;                                // the fight is won here or over there
        bool cinematic;
    };

    struct Victim {
        State   state = State::Up;
        Why     why = Why::None;
        uint8_t number = 0, downs = 0, revives = 0;
        float   left = 0.0f, whole = 0.0f, both = 0.0f, gone = 0.0f;
        bool    away = false;                    // ... gone counts because he left, not because he is silent

        void NewEncounter() { const uint8_t n = number; *this = Victim{}; number = n; }
        bool CanGoDown(const Rules& r, const Partner& p, const Reviver& ours) const
        {
            return state == State::Up && r.bleed > 0.0f && (!r.maxDowns || downs < r.maxDowns)
                && p.Here(kNoHelp) && (p.Is() == State::Up || ours.Unanswered(p));
        }
        void GoDown(const Rules& r)
        {
            state = State::Down; why = Why::None; ++downs; if (!++number) number = 1;
            whole = left = r.bleed * (revives >= 2 ? 0.5f : 1.0f - 0.25f * revives);
            both = gone = 0.0f;
        }
        bool Held(const Partner& p) const { return p.s.revives == number && p.s.progress && p.silence <= kNoHelp; }

        Act Tick(float dt, const Now& n, const Partner& p, const Reviver& ours)
        {
            if (n.dead) { if (state != State::Dead) { state = State::Dead; why = Why::Killed; } return Act::None; }
            if (state != State::Down) return Act::None;
            if (n.runEnds) return Act::None;                                     // the run ends by itself now
            if (n.won) return Up(Why::EncounterWon);
            if (n.cinematic) return Up(Why::Cinematic);
            if (Held(p) && p.s.progress == 255) { ++revives; return Up(Why::Revived); }
            const bool nowAway = p.Is() == State::Away;
            gone = p.Here() || nowAway != away ? 0.0f : gone + dt;               // two reasons, two clocks
            away = nowAway;
            if (gone >= (away ? kLeft : kLineCut - kSilent)) return Up(Why::PartnerGone);
            both = p.Here() && p.Is() == State::Down && !ours.Unanswered(p) ? both + dt : 0.0f;
            if (both >= kBothDown) return Die(Why::BothDown);
            if (Held(p) || !p.Here() || p.Is() == State::Dead) return Act::None; // the clock stands still; his death ends the run, not our clock
            left -= dt;
            return left <= -kLate && p.Here(kLate) ? Die(Why::BledOut) : Act::None;   // only while we would have heard of a hold
        }
        Act Die(Why w) { state = State::Dead; why = w; return Act::Die; }
    private:
        Act Up(Why w) { state = State::Up; why = w; return Act::GetUp; }
    };

    inline CoopDownState Fill(bool inEncounter, const Victim& v, const Reviver& r)
    {
        CoopDownState s{};
        if (!inEncounter) return s;
        s.state = static_cast<uint8_t>(v.state);
        s.number = v.number;
        s.revives = r.number;
        s.progress = r.Wire();
        if (v.state != State::Down) return s;
        const float left = v.left > 0.0f ? v.left : 0.0f;
        s.secondsLeft = static_cast<uint8_t>(left + 0.999f);
        s.shareLeft = static_cast<uint8_t>(v.whole > 0.0f ? 255.0f * left / v.whole : 0.0f);
        return s;
    }
}
