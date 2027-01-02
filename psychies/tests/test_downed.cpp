// Psychies No Return Co-op. Copyright (C) 2026 Psych. GPL-3.0, see LICENSE; attribution terms: NOTICE-PSYCHIES and NOTICE.
// Offline tests for: DOWNED + REVIVE (coop/downed-rules.hpp). Build and run: psychies\tests\run-tests.bat
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <initializer_list>
#include <limits>

#include "coop/downed-rules.hpp"

static int g_pass = 0, g_fail = 0;
#define CHECK(cond) do { if (cond) ++g_pass; else { ++g_fail; std::printf("FAIL %s:%d  %s\n", __FILE__, __LINE__, #cond); } } while (0)
#define RUN(fn) do { const int f0 = g_fail; fn(); std::printf("%-44s %s\n", #fn, g_fail == f0 ? "PASS" : "FAIL"); } while (0)

using namespace coop::downed;

static constexpr float kDt = 1.0f / 64.0f;                 // exact in a float, so whole seconds come out exact
static constexpr Now kFight{};
static const Rules k30 = RulesFor(30, 0);

static bool Near(float a, float b) { return std::fabs(a - b) < 1e-3f; }

static Partner Is(State s, uint8_t number = 0, uint8_t revives = 0, uint8_t progress = 0, float silence = 0.0f)
{
    Partner p;
    p.s.state = static_cast<uint8_t>(s); p.s.number = number; p.s.revives = revives; p.s.progress = progress;
    p.silence = silence;
    return p;
}

static Act Run(Victim& v, float seconds, const Partner& p, const Now& n = kFight, const Reviver& r = {})
{
    for (float t = 0.0f; t < seconds; t += kDt)
        if (const Act a = v.Tick(kDt, n, p, r); a != Act::None) return a;
    return Act::None;
}

static Victim Downed(const Rules& r = k30) { Victim v; v.GoDown(r); return v; }

static Victim Fallen(const Rules& r = k30)                 // ... for two seconds
{
    Victim v = Downed(r);
    Run(v, 2.0f, Is(State::Up));
    return v;
}

static void HostSetting()
{
    CHECK(NextBleed(0) == 20 && NextBleed(20) == 30 && NextBleed(30) == 45 && NextBleed(45) == 60 && NextBleed(60) == 0);
    CHECK(NextBleed(25) == 30 && NextBleed(255) == 0);
    for (int s = 0; s < 256; ++s) CHECK(CleanBleed(static_cast<uint8_t>(s)) == (s == 20 || s == 30 || s == 45 || s == 60 ? s : 0));
    CHECK(kBleedDefault == 30 && CleanBleed(kBleedDefault) == 30);
    CHECK(k30.bleed == 30.0f && k30.maxDowns == 0);
    CHECK(Near(RulesFor(30, 1).bleed, 24.0f) && RulesFor(30, 1).maxDowns == 0);                     // HARDER
    CHECK(Near(RulesFor(30, 2).bleed, 20.0f) && RulesFor(30, 2).maxDowns == 3);                     // HARDEST
    CHECK(Near(RulesFor(60, 9).bleed, 40.0f) && RulesFor(60, 9).maxDowns == 3);                     // a bad byte = HARDEST
    CHECK(RulesFor(0, 0).bleed == 0.0f && RulesFor(0, 2).bleed == 0.0f);                            // OFF stays OFF
}

static void KillMoves()
{
    CHECK(KillMove(2) && KillMove(0x10) && !KillMove(0));
    constexpr uint64_t kStrikeA = 0x00010000C0002100ull, kStrikeB = 0x0001020040002100ull;           // plain enemy strikes, from the logs of B4.68
    CHECK(!KillMove(kStrikeA) && !KillMove(kStrikeB) && KillMove(kStrikeA | 2) && KillMove(kStrikeB | 0x10));
}

static void PullHimOff()
{
    CHECK(Struggle(2) && Struggle(0x0001020010202162ull));                                           // 5338DE5A78A316A6, the runner's grab
    CHECK(!Struggle(0) && !Struggle(0x10) && !Struggle(0x12) && !Struggle(0x08000002) && !Struggle(0x18202162));
    constexpr float kPi = 3.1415927f, kNan = std::numeric_limits<float>::quiet_NaN();
    for (float turn = -3.0f; turn < 3.2f; turn += 0.5f) {                                             // the enemy at 0 looks along `turn`, we stand 1 m behind him
        const float s = std::sin(turn), c = std::cos(turn);
        CHECK(CanPull(-s, 0.0f, -c, turn, turn) && CanPull(-s, 0.0f, -c, turn, turn + 0.7f) && CanPull(-s, 0.9f, -c, turn, turn - 0.7f));
        CHECK(CanPull(-s, 0.0f, -c, turn, turn + 1.2f) && CanPull(-s, 0.0f, -c, turn, turn - 1.2f));      // 69 degrees past him
        CHECK(!CanPull(s, 0.0f, c, turn, turn + kPi));                                               // in front of him
        CHECK(!CanPull(-s, 0.0f, -c, turn, turn + kPi) && !CanPull(-s, 0.0f, -c, turn, turn + 1.25f)); // not looking at him
        CHECK(!CanPull(-2.1f * s, 0.0f, -2.1f * c, turn, turn) && CanPull(-1.9f * s, 0.0f, -1.9f * c, turn, turn));
        CHECK(!CanPull(-s, 1.1f, -c, turn, turn) && !CanPull(-s, -1.1f, -c, turn, turn));
        for (const float side : { -1.0f, 1.0f }) {                                                    // beside him, and 15 and 25 degrees ahead of that
            const auto at = [&](float off) { const float a = turn + 3.1415927f + side * off; return CanPull(std::sin(a), 0.0f, std::cos(a), turn, a + 3.1415927f); };
            CHECK(at(1.57f) && at(1.83f) && !at(2.01f));
        }
        CHECK(CanSave(-1.5f * s, -1.5f * c, turn) && !CanSave(-1.7f * s, -1.7f * c, turn) && !CanSave(s, c, turn));
        for (const float side : { -1.0f, 1.0f }) {                                                    // 50 and 60 degrees off straight behind
            CHECK(CanSave(-std::sin(turn + side * 0.87f), -std::cos(turn + side * 0.87f), turn) && !CanSave(-std::sin(turn + side * 1.05f), -std::cos(turn + side * 1.05f), turn));
        }
    }
    CHECK(!CanSave(kNan, -1.0f, 0.0f) && !CanSave(0.0f, -1.0f, kNan));
    CHECK(!CanPull(kNan, 0.0f, -1.0f, 0.0f, 0.0f) && !CanPull(0.0f, kNan, -1.0f, 0.0f, 0.0f) && !CanPull(0.0f, 0.0f, -1.0f, kNan, 0.0f) && !CanPull(0.0f, 0.0f, -1.0f, 0.0f, kNan));
    CHECK(kPullHard < kPullStunTry && kPullStunTry < kPullBlock && kPullBlock < kPullStun);
}

static void HealthHook()
{
    using S = State; using H = HookAct;
    CHECK(HookPlan(S::Up, true, false) == H::Catch && HookPlan(S::Up, false, false) == H::Through);
    CHECK(HookPlan(S::Up, true, true) == H::Through && HookPlan(S::Up, false, true) == H::Through);  // standing: a grab or a finisher is the game's own kill
    for (int i = 0; i < 4; ++i) {
        CHECK(HookPlan(S::Down, i & 1, i & 2) == H::Absorb);                                         // on the ground nothing hurts or finishes him
        CHECK(HookPlan(S::Dead, i & 1, i & 2) == H::Through && HookPlan(S::Away, i & 1, i & 2) == H::Through);
    }
}

static void WhoGoesDown()
{
    const Reviver none;
    Victim v;
    CHECK(v.CanGoDown(k30, Is(State::Up), none));
    CHECK(!v.CanGoDown(RulesFor(0, 0), Is(State::Up), none));                                        // OFF
    CHECK(!v.CanGoDown(k30, Is(State::Away), none) && !v.CanGoDown(k30, Is(State::Dead), none) && !v.CanGoDown(k30, Is(State::Down, 1), none));
    CHECK(v.CanGoDown(k30, Is(State::Up, 0, 0, 0, kNoHelp), none) && !v.CanGoDown(k30, Is(State::Up, 0, 0, 0, 3.1f), none));   // nobody there to help
    CHECK(!v.CanGoDown(k30, Partner{}, none));                                                       // a new connection: nothing heard yet

    Reviver r; r.number = 7; r.done = true;                                                          // he is getting up this moment
    CHECK(v.CanGoDown(k30, Is(State::Down, 7), r));
    CHECK(!v.CanGoDown(k30, Is(State::Down, 8), r) && !v.CanGoDown(k30, Is(State::Down, 7, 0, 0, 3.1f), r));
    r.done = false;
    CHECK(!v.CanGoDown(k30, Is(State::Down, 7), r));                                                 // still holding: both would lie there

    v.GoDown(k30);
    CHECK(!v.CanGoDown(k30, Is(State::Up), none));                                                   // no second down
    v.state = State::Dead;
    CHECK(!v.CanGoDown(k30, Is(State::Up), none));

    const Rules hardest = RulesFor(30, 2);
    Victim x;
    for (int i = 0; i < 3; ++i) { CHECK(x.CanGoDown(hardest, Is(State::Up), none)); x.GoDown(hardest); x.state = State::Up; }
    CHECK(!x.CanGoDown(hardest, Is(State::Up), none) && x.CanGoDown(k30, Is(State::Up), none));      // 3 on HARDEST, else no limit
    x.NewEncounter();
    CHECK(x.CanGoDown(hardest, Is(State::Up), none) && x.number == 3 && x.downs == 0);               // the number goes on, the count does not
}

static void GoingDown()
{
    Victim v = Downed();
    CHECK(v.state == State::Down && v.why == Why::None && v.number == 1 && v.downs == 1 && v.left == 30.0f && v.whole == 30.0f);
    v.both = v.gone = 9.0f; v.left = 1.0f; v.state = State::Up;
    v.GoDown(k30);
    CHECK(v.number == 2 && v.both == 0.0f && v.gone == 0.0f && v.left == 30.0f);

    const float want[5] = { 30.0f, 22.5f, 15.0f, 15.0f, 15.0f };                                     // each revive shortens the next one, never under half
    for (int i = 0; i < 5; ++i) { Victim w; w.revives = static_cast<uint8_t>(i); w.GoDown(k30); CHECK(w.whole == want[i] && w.left == want[i]); }

    Victim w; w.number = 254;
    w.GoDown(k30); CHECK(w.number == 255);
    w.GoDown(k30); CHECK(w.number == 1);                                                             // never 0: 0 = no hold
    w.revives = 2; w.NewEncounter();
    CHECK(w.number == 1 && w.revives == 0 && w.downs == 0 && w.state == State::Up && w.left == 0.0f);
}

static void Clock()
{
    const Partner up = Is(State::Up);
    Victim v = Downed();
    CHECK(Run(v, 30.0f, up) == Act::None && Near(v.left, 0.0f) && v.state == State::Down);
    CHECK(Run(v, kLate - 2 * kDt, up) == Act::None);                                                 // what is on its way still counts
    CHECK(Run(v, 3 * kDt, up) == Act::Die && v.state == State::Dead && v.why == Why::BledOut);
    CHECK(Run(v, 5.0f, up) == Act::None && v.why == Why::BledOut);                                   // told once
    Now dead{}; dead.dead = true;
    CHECK(v.Tick(kDt, dead, up, {}) == Act::None && v.why == Why::BledOut);

    Victim z = Downed();                                                                             // the game stands still
    for (int i = 0; i < 1000; ++i) z.Tick(0.0f, kFight, up, {});
    CHECK(z.left == 30.0f);

    Victim u; CHECK(Run(u, 99.0f, up) == Act::None && u.state == State::Up);                         // not down: nothing runs
}

static void ClockStands()
{
    Victim v = Fallen();
    const float was = v.left;
    const auto stands = [&](const Partner& p, bool want) {
        Victim w = v; const float l = w.left;
        w.Tick(kDt, kFight, p, {});
        return want ? w.left == l : w.left < l;
    };
    CHECK(stands(Is(State::Up), false));
    CHECK(stands(Is(State::Up, 0, 1, 1), true) && stands(Is(State::Up, 0, 1, 100), true));           // he holds us
    CHECK(stands(Is(State::Up, 0, 2, 50), false) && stands(Is(State::Up, 0, 1, 0), false));          // ... or an older down of ours, or nobody
    CHECK(stands(Is(State::Up, 0, 0, 0, kSilent), false) && stands(Is(State::Up, 0, 0, 0, 1.01f), true));   // silent
    CHECK(stands(Is(State::Up, 0, 1, 50, 2.0f), true) && v.Held(Is(State::Up, 0, 1, 50, kNoHelp)) && !v.Held(Is(State::Up, 0, 1, 50, 3.1f)));
    CHECK(stands(Is(State::Dead), true) && stands(Is(State::Away), true));                           // his death ends the run, not our clock

    // a hold that is let go: the clock goes on where it stood
    CHECK(Run(v, 4.0f, Is(State::Up, 0, 1, 60)) == Act::None && v.left == was);
    CHECK(Run(v, 1.0f, Is(State::Up)) == Act::None && Near(v.left, was - 1.0f));
    // a hold that starts while the clock already shows 0
    v.left = -0.4f;
    CHECK(Run(v, 5.0f, Is(State::Up, 0, 1, 60)) == Act::None && v.Tick(kDt, kFight, Is(State::Up, 0, 1, 255), {}) == Act::GetUp);
}

static void OrderOfThings()
{
    const Partner done = Is(State::Up, 0, 1, 255);
    Now n{};
    // 1 our own death
    Victim v = Fallen(); n = {}; n.dead = n.won = n.cinematic = true;
    CHECK(v.Tick(kDt, n, done, {}) == Act::None && v.state == State::Dead && v.why == Why::Killed);
    Victim u; n = {}; n.dead = true;
    CHECK(u.Tick(kDt, n, done, {}) == Act::None && u.state == State::Dead && u.why == Why::Killed);  // also from Up
    // 2 the run ends: everything freezes, nothing kills, nobody stands up
    v = Fallen(); v.left = 0.1f; n = {}; n.runEnds = n.won = n.cinematic = true;
    CHECK(Run(v, 20.0f, done, n) == Act::None && v.state == State::Down && v.left == 0.1f && v.revives == 0);
    CHECK(Run(v, 20.0f, Is(State::Down, 3), n) == Act::None && Run(v, 20.0f, Partner{}, n) == Act::None && v.state == State::Down);
    n.dead = true; v.Tick(kDt, n, done, {}); CHECK(v.state == State::Dead);
    // 3 the fight is won: up, whatever else goes on
    v = Fallen(); v.left = -0.49f; n = {}; n.won = n.cinematic = true;
    CHECK(v.Tick(kDt, n, done, {}) == Act::GetUp && v.why == Why::EncounterWon && v.state == State::Up && v.revives == 0);
    // 4 a boss's entrance
    v = Fallen(); n.won = false;
    CHECK(v.Tick(kDt, n, done, {}) == Act::GetUp && v.why == Why::Cinematic);
    // 5 the finished hold, also when the clock already shows 0
    v = Fallen(); v.left = -0.49f;
    CHECK(v.Tick(kDt, kFight, done, {}) == Act::GetUp && v.why == Why::Revived && v.revives == 1 && v.state == State::Up);
    CHECK(v.Tick(kDt, kFight, done, {}) == Act::None && v.revives == 1);                             // once
    // a finished hold beats his own death and his own down
    v = Fallen(); CHECK(v.Tick(kDt, kFight, Is(State::Dead, 0, 1, 255), {}) == Act::GetUp);
    v = Fallen(); CHECK(v.Tick(kDt, kFight, Is(State::Down, 4, 1, 255), {}) == Act::GetUp);
    // the end of another down, or one heard long ago, does not
    v = Fallen(); CHECK(v.Tick(kDt, kFight, Is(State::Up, 0, 2, 255), {}) == Act::None);
    v = Fallen(); CHECK(v.Tick(kDt, kFight, Is(State::Up, 0, 1, 255, 3.1f), {}) == Act::None);
}

static void BothDown()
{
    const Partner down = Is(State::Down, 5);
    Victim v = Fallen();
    CHECK(Run(v, kBothDown - 2 * kDt, down) == Act::None);
    CHECK(Run(v, 3 * kDt, down) == Act::Die && v.why == Why::BothDown && v.state == State::Dead);
    v = Fallen();                                                                                    // he got up in between: a new second
    Run(v, 0.9f, down); Run(v, kDt, Is(State::Up));
    CHECK(Run(v, 0.9f, down) == Act::None);
    v = Fallen();                                                                                    // his silence is not his down
    CHECK(Run(v, 5.0f, Is(State::Down, 5, 0, 0, 1.5f)) == Act::None && v.both == 0.0f);
    v = Fallen();                                                                                    // dead is not down: the clock never kills after it
    CHECK(Run(v, 90.0f, Is(State::Dead, 5)) == Act::None && v.state == State::Down);
    Reviver r; r.number = 5; r.done = true;                                                          // our finished hold is on its way to him
    v = Fallen();
    CHECK(Run(v, 5.0f, down, kFight, r) == Act::None);
    r.number = 4; CHECK(Run(v, 1.1f, down, kFight, r) == Act::Die);                                  // ... that was an older down of his
    v = Fallen(); r.number = 5; r.done = false; CHECK(Run(v, 1.1f, down, kFight, r) == Act::Die);
}

static void SilenceAndGone()
{
    // seconds until we get up, the way the line gives them: silence grows with the time
    const auto until = [](Partner p, float silence) {
        Victim v = Fallen();
        const float left = v.left;
        for (float t = 0.0f; t < 40.0f; t += kDt) {
            p.silence = silence + t;
            const Act a = v.Tick(kDt, kFight, p, {});
            if (a == Act::GetUp) { CHECK(v.why == Why::PartnerGone && left - v.left <= kSilent + 2 * kDt); return t; }
            if (a == Act::Die) return -1.0f;
        }
        return 99.0f;
    };
    const float cut = until(Is(State::Up), 0.0f);
    CHECK(cut >= kLineCut - 0.1f && cut <= kLineCut + kSilent + 0.1f);
    const float cutDown = until(Is(State::Down, 3), 0.95f);                                          // both down and the line dies: nobody dies of it
    CHECK(cutDown > 8.9f && cutDown < 10.2f);
    CHECK(until(Is(State::Up, 0, 1, 50), 0.0f) == cut);                                              // cut in the middle of a hold
    // he left, lost his encounter or loads
    Victim v = Fallen();
    CHECK(Run(v, kLeft - 2 * kDt, Is(State::Away)) == Act::None && Run(v, 3 * kDt, Is(State::Away)) == Act::GetUp && v.why == Why::PartnerGone && v.revives == 0);
    // a new connection's zero packet, then his first real one: nothing is lost
    v = Fallen(); const float left = v.left;
    Partner fresh; fresh.silence = 1e9f;
    CHECK(Run(v, 1.0f, fresh) == Act::None && v.left == left);
    CHECK(v.Tick(kDt, kFight, Is(State::Up), {}) == Act::None && v.gone == 0.0f && v.left < left);
    CHECK(Run(v, 1.9f, fresh) == Act::None);                                                         // ... and it counts from the start again
    // a short cut is no free help
    v = Fallen();
    CHECK(Run(v, 8.0f, Is(State::Up, 0, 0, 0, 5.0f)) == Act::None && v.Tick(kDt, kFight, Is(State::Up), {}) == Act::None && v.state == State::Down && v.gone == 0.0f);
}

static void Hold(Reviver& r, float seconds, const Partner& p, bool canAct = true, float dist = 1.0f, bool button = true, bool hit = false)
{
    for (float t = 0.0f; t < seconds; t += kDt) r.Tick(kDt, p, canAct, dist, button, hit);
}

static void HoldFromStartToEnd()
{
    const Partner down = Is(State::Down, 9);
    Reviver r;
    CHECK(r.Wire() == 0 && r.Progress() == 0.0f && r.CanStart(down, true, 1.0f));
    r.Tick(kDt, down, true, 1.0f, true, false);
    CHECK(r.number == 9 && r.Wire() >= 1 && !r.done && !r.CanStart(down, true, 1.0f));               // the prompt goes
    Hold(r, 2.5f - kDt, down);
    CHECK(Near(r.Progress(), 0.5f) && r.Wire() == 50);
    Hold(r, 2.5f - 2 * kDt, down); CHECK(!r.done && r.Wire() < 101);
    Hold(r, 3 * kDt, down);        CHECK(r.done && r.Wire() == 255 && r.Progress() == 1.0f && r.Unanswered(down));
    // said until he answers, whatever we do meanwhile
    Hold(r, 20.0f, down, false, 50.0f, false, true);
    CHECK(r.done && r.number == 9 && r.Wire() == 255);
    CHECK(r.Unanswered(Is(State::Down, 9, 0, 0, kNoHelp)) && !r.Unanswered(Is(State::Down, 9, 0, 0, 3.1f)));   // ... but a dead line is no "in a moment"
    r.Tick(kDt, Is(State::Up, 9), true, 1.0f, false, false);
    CHECK(r.number == 0 && !r.done && r.Wire() == 0 && !r.Unanswered(down));
}

static void HoldStarts()
{
    const Partner down = Is(State::Down, 9);
    const auto starts = [](const Partner& p, bool canAct, float dist, bool button, bool hit) {
        Reviver r; r.Tick(kDt, p, canAct, dist, button, hit); return r.number != 0;
    };
    CHECK(starts(down, true, kRange, true, false) && !starts(down, true, kRange + 0.01f, true, false) && !starts(down, true, NAN, true, false));
    CHECK(!starts(down, false, 1.0f, true, false) && !starts(down, true, 1.0f, false, false) && !starts(down, true, 1.0f, true, true));
    CHECK(!starts(Is(State::Up, 9), true, 1.0f, true, false) && !starts(Is(State::Dead, 9), true, 1.0f, true, false) && !starts(Partner{}, true, 1.0f, true, false));
    CHECK(starts(Is(State::Down, 9, 0, 0, kNoHelp), true, 1.0f, true, false) && !starts(Is(State::Down, 9, 0, 0, 3.1f), true, 1.0f, true, false));
}

static void HoldEnds()
{
    const Partner down = Is(State::Down, 9);
    const auto ends = [&](const Partner& p, bool canAct, float dist, bool button, bool hit) {
        Reviver r; Hold(r, 3.0f, down); r.Tick(kDt, p, canAct, dist, button, hit);
        return r.number == 0 && r.t == 0.0f && r.Wire() == 0 && r.release == button;
    };
    CHECK(!ends(down, true, 1.0f, true, false));
    CHECK(ends(down, true, 1.0f, false, false) && ends(down, false, 1.0f, true, false) && ends(down, true, 1.0f, true, true));
    CHECK(ends(Is(State::Down, 9, 0, 0, 3.1f), true, 1.0f, true, false) && ends(Is(State::Down, 10), true, 1.0f, true, false));
    CHECK(ends(Is(State::Up, 9), true, 1.0f, true, false) && ends(Is(State::Dead, 9), true, 1.0f, true, false) && ends(Partner{}, true, 1.0f, true, false));
    CHECK(ends(down, true, NAN, true, false));
    // he may slide a metre from where we had him nearest, never out of reach
    CHECK(!ends(down, true, 2.0f, true, false) && ends(down, true, 2.01f, true, false));
    Reviver r; Hold(r, 1.0f, down, true, 2.1f);
    Hold(r, kDt, down, true, 2.99f); CHECK(r.number == 9);
    Hold(r, kDt, down, true, 3.01f); CHECK(r.number == 0);
    Reviver n; Hold(n, 1.0f, down, true, 2.1f); Hold(n, kDt, down, true, 0.5f);                      // nearer: from there now
    Hold(n, kDt, down, true, 1.6f); CHECK(n.number == 0);
}

static void HoldAgain()
{
    Reviver r; Hold(r, 3.0f, Is(State::Down, 9)); Hold(r, kDt, Is(State::Down, 9), true, 1.0f, true, true);   // a hit ends it
    Hold(r, 9.0f, Is(State::Down, 9)); CHECK(r.number == 0);                                         // the button must come up first
    Hold(r, kDt, Is(State::Down, 9), true, 1.0f, false);
    Hold(r, 1.0f, Is(State::Down, 9)); CHECK(r.number == 9 && Near(r.t, 1.0f));                      // from the start
    // helped up, down again before the button came up
    Hold(r, 5.0f, Is(State::Down, 9)); CHECK(r.done);
    Hold(r, 1.0f, Is(State::Down, 10)); CHECK(r.number == 0);
    Hold(r, kDt, Is(State::Down, 10), true, 1.0f, false); Hold(r, kDt, Is(State::Down, 10)); CHECK(r.number == 10 && !r.done);
    // the game stands still: nothing grows
    Reviver z; z.Tick(0.0f, Is(State::Down, 9), true, 1.0f, true, false);
    CHECK(z.number == 9 && z.t == 0.0f && z.Wire() == 1);
}

static void ACutKillsNobody()
{
    Victim v = Fallen(); v.left = 0.3f;
    for (float t = 0.0f; t < 5.0f; t += kDt) CHECK(v.Tick(kDt, kFight, Is(State::Up, 0, 0, 0, t), {}) == Act::None);
    Victim w = v;
    CHECK(Run(v, 2.0f, Is(State::Up, 0, 1, 50)) == Act::None && v.Tick(kDt, kFight, Is(State::Up), {}) == Act::Die);   // held in the first packet after it, then let go
    CHECK(w.Tick(kDt, kFight, Is(State::Up), {}) == Act::Die && w.why == Why::BledOut);                                // nobody holds him
}

static void SilentThenGone()
{
    Victim v = Fallen(); Partner fresh; fresh.silence = 1e9f;
    CHECK(Run(v, 6.0f, Is(State::Up, 0, 0, 0, 5.0f)) == Act::None && Run(v, kLeft - 0.1f, fresh) == Act::None && Run(v, 0.2f, fresh) == Act::GetUp);
    v = Fallen(); float t = 0.0f;
    for (; t < 20.0f && v.Tick(kDt, kFight, Is(State::Up, 0, 0, 0, t), {}) == Act::None; t += kDt) {}
    CHECK(Near(std::round(t * 10.0f), kLineCut * 10.0f));
}

static Partner Send(const CoopDownState& s)                // as the State packet carries it
{
    uint8_t wire[sizeof(CoopDownState)]; std::memcpy(wire, &s, sizeof wire);
    Partner p; std::memcpy(&p.s, wire, sizeof wire);
    return p;
}

static void Wire()
{
    static constexpr CoopDownState kZero{};
    Victim v; Reviver r;
    v.GoDown(k30); r.number = 3; r.done = true;
    CHECK(!std::memcmp(&kZero, "\0\0\0\0\0\0", 6));
    const CoopDownState away = Fill(false, v, r);
    CHECK(!std::memcmp(&away, &kZero, sizeof kZero) && Send(away).Is() == State::Away && !Send(away).Here());
    CHECK(Partner{}.Is() == State::Away && !Partner{}.Here());

    v = Victim{}; r = Reviver{};
    CoopDownState s = Fill(true, v, r);
    CHECK(Send(s).Is() == State::Up && s.state == 1 && s.number == 0 && s.secondsLeft == 0 && s.shareLeft == 0 && s.revives == 0 && s.progress == 0);
    v.GoDown(k30); s = Fill(true, v, r);
    CHECK(Send(s).Is() == State::Down && s.state == 2 && s.number == 1 && s.secondsLeft == 30 && s.shareLeft == 255);
    v.left = 15.0f; s = Fill(true, v, r); CHECK(s.secondsLeft == 15 && s.shareLeft == 127);
    v.left = 14.2f; CHECK(Fill(true, v, r).secondsLeft == 15);
    v.left = -0.3f; s = Fill(true, v, r); CHECK(s.secondsLeft == 0 && s.shareLeft == 0);
    v.whole = 0.0f; v.left = 1.0f; CHECK(Fill(true, v, r).shareLeft == 0);
    Victim w; w.GoDown(RulesFor(60, 0)); CHECK(Fill(true, w, r).secondsLeft == 60 && Fill(true, w, r).shareLeft == 255);
    w.state = State::Up; s = Fill(true, w, r); CHECK(s.state == 1 && s.secondsLeft == 0 && s.shareLeft == 0 && s.number == 1);
    w.state = State::Dead; CHECK(Fill(true, w, r).state == 3);
    CHECK(Is(State::Down, 1, 0, 0, kSilent).Here() && !Is(State::Down, 1, 0, 0, 1.01f).Here() && Is(State::Down, 1, 0, 0, 2.9f).Here(kNoHelp));
}

// Both ends over the wire: down, held, up, down again, with the numbers running over 255.
static void BothEnds()
{
    Victim v; Reviver r;
    v.number = 253;
    for (int i = 0; i < 4; ++i) {
        v.GoDown(k30);
        CHECK(v.number && v.number == (i < 2 ? 254 + i : i - 1));
        Act a = Act::None; float t = 0.0f;
        for (; t < 20.0f && a == Act::None; t += kDt) {
            r.Tick(kDt, Send(Fill(true, v, Reviver{})), true, 1.0f, t > 1.0f, false);
            a = v.Tick(kDt, kFight, Send(Fill(true, Victim{}, r)), Reviver{});
        }
        CHECK(a == Act::GetUp && v.why == Why::Revived && t > 5.9f && t < 6.2f && Near(v.left, v.whole - 1.0f - kDt));
        r.Tick(kDt, Send(Fill(true, v, Reviver{})), true, 1.0f, true, false);
        CHECK(r.number == 0 && r.release && r.Wire() == 0);
        r.Tick(kDt, Send(Fill(true, v, Reviver{})), true, 1.0f, false, false);
    }
    CHECK(v.revives == 4 && v.downs == 4);
}

int main()
{
    RUN(HostSetting);
    RUN(KillMoves);
    RUN(PullHimOff);
    RUN(HealthHook);
    RUN(WhoGoesDown);
    RUN(GoingDown);
    RUN(Clock);
    RUN(ClockStands);
    RUN(OrderOfThings);
    RUN(BothDown);
    RUN(SilenceAndGone);
    RUN(HoldFromStartToEnd);
    RUN(HoldStarts);
    RUN(HoldEnds);
    RUN(HoldAgain);
    RUN(ACutKillsNobody);
    RUN(SilentThenGone);
    RUN(Wire);
    RUN(BothEnds);
    std::printf("\ntest_downed: %d passed, %d failed\n", g_pass, g_fail);
    return g_fail ? 1 : 0;
}
