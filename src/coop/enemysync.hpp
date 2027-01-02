// Modified for Psychies No Return Co-op by Psych since 2 December 2026. GPL-3.0; terms: NOTICE and, for Psych's changes, NOTICE-PSYCHIES.
#pragma once

#include <cstddef>
#include <cstdint>

#include "sid/sid.hpp"

// M2: shared enemies.
//  - Damage / deaths both ways (NEVT_COOP_ENEMY, see net-protocol.hpp).
//  - Positions from the host (NetPacketType::CoopEnemies): on the partner every enemy the host
//    lists becomes a "follower" -- its own AI is switched off and it moves where the host's is.
namespace coop::enemies {

    void Tick(float dt);                                   // while connected, from CoopTick
    void OnEvent(uint8_t senderSlot, const uint8_t* data, uint8_t size);
    void OnHostState(const uint8_t* data, size_t size);    // partner: CoopEnemies packet from the host
    void OnHostAlive(const uint8_t* data, size_t size);    // partner: CoopAlive snapshot from the host
    void SendAliveSnapshot();                              // host: every enemy alive here -> partners
    // Encounter barrier. A new epoch drops this round's bookkeeping, and any
    // wave / enemy packet stamped with another epoch is ignored.
    void SetEncounterEpoch(uint32_t epoch);
    void ForgetRound();                                    // in the Hideout / out of the run: nothing left to rejoin
    uint32_t EncounterEpoch();                             // the current one (0 = none)
    void NoteShot(uint32_t shooterId);                     // host, from the shot hook (any thread): an enemy fired
    void OnEnemyFire(uint8_t senderSlot, const uint8_t* data, uint8_t size);   // partner: copy fires
    void OnEnemyWeapon(uint8_t senderSlot, const uint8_t* data, uint8_t size); // partner: the host's enemy holds this weapon
    void OnHoldout(uint8_t senderSlot, const uint8_t* data, uint8_t size);     // partner: the host's HOLDOUT counters
    void OnBossIgc(uint8_t senderSlot, const uint8_t* data, uint8_t size);     // either way: the partner's Rat King cinematic plays
    void OnCapture(uint8_t senderSlot, const uint8_t* data, uint8_t size);     // the partner's CAPTURE safe: which one, is it open
    bool RatKingReplayNow();                                                  // this thread replays a partner's hit whose share the stalker gets by message
    bool HoldoutBuddyDead();                                                  // the HOLDOUT defend-buddy was killed on this PC
    void OnEncEnd(uint8_t senderSlot, const uint8_t* data, uint8_t size);      // partner: its encounter took its success path
    bool EncounterDecided();                                                  // any thread. The fight is won here, or the partner has won this round: nobody may die in it any more
    void OnEnemyStatus(uint8_t senderSlot, const uint8_t* data, uint8_t size); // an enemy burning / stunned on its AI owner
    void OnEnemyGore(uint8_t senderSlot, const uint8_t* data, uint8_t size);   // gore pieces / legless / corpse rest point from the other PC
    uint32_t GoreGeneration();
    void NoteGoreApplied(uintptr_t ch, const uint8_t* reqState, uint32_t generation);              // hk Gore_Apply (any thread): the severed pieces it applied
    bool TakeGoreForceSevere();                                               // hk Gore_BuildPieceState: OnEnemyGore spawns a severed piece
    void OnHunted(uint8_t senderSlot, const uint8_t* data, uint8_t size);      // client: the host's HUNTED seconds left
    void OnSlowTime(uint8_t senderSlot, const uint8_t* data, uint8_t size);    // either way: the partner's slow-time-on-headshot
    void OnTimeLimit(uint8_t senderSlot, const uint8_t* data, uint8_t size);   // client: the host's time-limit timer
    void OnWaveClock(uint8_t senderSlot, const uint8_t* data, uint8_t size);   // client: the host's wave countdown

    // Partner hit reactions: a partner's gunshot / arrow arrived (its replay already makes the
    // enemy react); any other partner hit is replayed with a (gunshot-style) hit reaction.
    void NotePartnerShot(uint8_t senderSlot);
    // capture client bullet impact location & AttackInfo hit-zone metadata -> host (NEVT_COOP_ENEMY_HIT)
    struct LocalBulletHitCapture {
        uint32_t victimPid;
        uint64_t weapon;
        float    damage;
        float    relPos[3];
        float    hitDir[3];
        uint64_t hitPart;
        uint64_t entry40;
        uint16_t hitJointIdx;
        uint8_t  hasHitJoint;
        uint8_t  hitFlags9B4;
        uint8_t  hitFlags9B5;
        uint8_t  hitFlags;     // kCoopHit*
    };
    void NoteLocalBulletHit(const LocalBulletHitCapture& hit);
    void NoteLocalThrowHit(uint32_t victimPid);            // any thread: our player's bottle / brick hit this process
    void OnEnemyHit(uint8_t senderSlot, const uint8_t* data, uint8_t size);
    // enemy throws. NoteEnemyThrow from the EmitThrownProjectile / EmitProjectileGrenade hooks (any thread);
    // the AI owner sends NEVT_COOP_ENEMY_THROW, the other PC throws the same item from its copy (OnEnemyThrow).
    struct EnemyThrowCapture {
        uint32_t pid;          // thrower ProcessId (+0x94)
        uint64_t kind, item;
        float    from[3], to[3], vel[3];
    };
    void NoteEnemyThrow(const EnemyThrowCapture& c);
    void OnEnemyThrow(uint8_t senderSlot, const uint8_t* data, uint8_t size);
    void OnBuddyEvent(uint8_t senderSlot, const uint8_t* data, uint8_t size);   // partner's friendly AI companion
    StringId64 LocalBuddy();                               // game thread: our announced AI companion (0 = none)
    StringId64 RemoteBuddyCopy();                          // game thread: our copy of the partner's companion (0 = none)
    void OnBuddyHurt(uint8_t senderSlot, const uint8_t* data, uint8_t size);    // an enemy hit the partner's copy of OUR companion
    void OnHoldoutDmg(uint8_t senderSlot, const uint8_t* data, uint8_t size);   // host: the client's HOLDOUT buddy damage total
    void OnBuddyFoe(uint8_t senderSlot, const uint8_t* data, uint8_t size);     // an enemy fights the other side's character via its copy
    // engine-thread safe. Our copy of the partner's companion: who attacked it (AttackDispatch hook), and its health
    // damage relayed to the partner's real companion (health hook; true = that health component is the copy's, take 0 here).
    bool IsRemoteBuddyCopyPtr(uintptr_t npc);
    void NoteRemoteBuddyCopyAttack(uint32_t attackerPid, uint8_t attackKind, uint64_t weaponSid);
    bool OnRemoteBuddyCopyDamaged(uintptr_t healthComp, float amount);

    // Melee reactions: for ~2 s after we land a melee hit on an enemy its animation is streamed
    // to the partner (CoopEnemyAnim); the partner's copy replays it, whatever weapon or move
    // caused it, then goes back to its own animation.
    void OnEnemyAnim(uint8_t senderSlot, const uint8_t* data, size_t size);
    void OnVictimPose(uint8_t senderSlot, const uint8_t* data, size_t size);
    void OnCombatPose(uint8_t senderSlot, const uint8_t* data, size_t size);   // partner: the host's enemy-in-combat pose   // CoopVictimPose: partner's execution victim
    bool IsPuppet(StringId64 npc);                         // game thread: true for partner / remote-buddy visual puppets
    bool IsClientOwned(StringId64 npc);                    // game thread: host = delegated to the client's AI, client = its AI runs here
    StringId64 EnemyByProcessId(uint32_t pid);             // host: the enemy with this process id (0 = not known)
    void Reset();                                          // session start / end

    // Engine-thread safe: is this process one of our followers? (root-locator guard)
    bool IsFollowerPtr(uintptr_t npc);
    // engine-thread safe: this attacker is a copy that replayed a partner-owned enemy's throw in the last 20 s
    // (its explosion / fire / gas hurts only in the owner's world, which relays the damage).
    bool IsThrowReplayAttacker(uintptr_t attacker);
    // engine-thread safe: true = this thrower is our copy of an enemy whose AI runs on the other PC (or did in the
    // last 30 s) and this is not our own replay -> EmitProjectileGrenade must not run (the owner's grenade is replayed here).
    bool MuteCopyGrenade(uintptr_t thrower);
    void MuteCopyDeathBurst(uintptr_t inf);            // engine-thread safe: the death burst of such a copy does no damage here

    // followers we place ourselves (combat-replayed / dogs) get the partner-copy body guards
    // (net-hooks Guarded). Lock-free, engine-thread safe; dying enemies are removed before their death runs.
    bool IsGuardedEnemyPtr(uintptr_t npc);
    void ClearGuardedEnemy(uintptr_t ptr, uint32_t pid);
    void ClearGuardedEnemyByHealth(uintptr_t healthComp);  // instant release on lethal hit before ragdoll starts
    void ClearAllGuardedEnemies();

    bool BossIgcActive();                                  // a Rat King cinematic starts / plays here (game thread)
    void TickDownedIgnore(bool self, bool partner);        // every frame, true = is down: enemies leave our player / the partner's copy alone (game thread)
    StringId64 PullTarget();                               // the enemy that holds the partner in a struggle we can end, 0 = none (game thread)
    void AskPull(StringId64 npc, uint32_t save, float left);   // we pull it off him: the PC that runs it is asked to let him go. save, left: anim::Pull
    // The game's own rescue the partner's PC has ready for the grab on him: its row in downed::anim::kSaves + 1, 0 = none. ap = its anchor (x, y, z,
    // yaw); runs = it has begun there (game thread)
    uint32_t SaveOffer(float (&ap)[4], bool& runs);
    bool IsCaptureSafe(StringId64 obj);                    // one of the four safes of CAPTURE
    bool JustPulledOff();                                  // the partner has just ended the grab on us, our player is still leaving it
}
