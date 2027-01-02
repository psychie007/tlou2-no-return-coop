// Modified for Psychies No Return Co-op by Psych since 2 December 2026. GPL-3.0; terms: NOTICE and, for Psych's changes, NOTICE-PSYCHIES.
#include "coop/coop.hpp"
#include "coop/enemysync.hpp"
#include "coop/worldsync.hpp"
#include "coop/world-order.hpp"
#include "coop/lootsync.hpp"
#include "coop/callouts.hpp"
#include "coop/audiosync.hpp"
#include "coop/version.hpp"
#include "coop/lobby.hpp"
#include "coop/lobbylink.hpp"
#include "coop/encountervote.hpp"
#include "coop/barrierflow.hpp"
#include "coop/gui2raw.hpp"             // board card marks
#include "coop/mpmenu.hpp"
#include "coop/nrunlock.hpp"
#include "coop/setupflow.hpp"           // kHideoutSubEllie / kHideoutSubAbby
#include "coop/nrdeath.hpp"
#include "coop/score-logic.hpp"         // one encounter result for both
#include "coop/lobbyui.hpp"
#include "coop/nrlook.hpp"
#include "coop/hurtguard.hpp"
#include "coop/combat-pose-logic.hpp"
#include "coop/backpack-logic.hpp"      // synced backpack take-off
#include "coop/aggro-logic.hpp"         // SpawnHandleMoved
#include "coop/wavecopy.hpp"            // WaveLookSeed
#include "coop/coopdiff-logic.hpp"      // CO-OP DIFFICULTY
#include "coop/presence-logic.hpp"      // partner pointer / GRABBED!
#include "coop/downed.hpp"
#include "coop/nrgate.hpp"               // borrowed-character run gate

#include "engine/script.hpp"
#include "engine/structs.hpp"
#include "engine/draw.hpp"
#include "net-session.hpp"
#include "session-lifecycle.hpp"   // Rejoin
#include "net-steam.hpp"
#include "net-engine.hpp"
#include "net-hooks.hpp"
#include "net-player.hpp"
#include "anim.hpp"
#include "pose-map.hpp"
#include "gun-pose.hpp"
#include "net-protocol.hpp"
#include "log.hpp"
#include "sid/sidbase.hpp"
#include "loader/config.hpp"
#include "loader/boot.hpp"              // AwaitHook: engine threads run while these are set
#include "net-common.hpp"   // g_base
#include "engine/gameinfo.hpp"
#include "safe-mem.hpp"

#include <safetyhook.hpp>

#include <Windows.h>
#include <Psapi.h>     // GetProcessMemoryInfo (kernel32 K32 export) for [perf-sys]
#include <cstdio>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>
#include <unordered_map>
#include <atomic>
#include <mutex>
#include <bit>
#include <algorithm>
#include <cmath>
#include <intrin.h>      // __rdtsc for [perf-hook]
#include <intrin.h>   // _ReturnAddress

extern bool multiplayer;   // match.cpp: gates the session/replication half of NetTick

namespace coop {
    std::filesystem::path GameDir()   // wide: a folder can have letters that this PC's code page lacks
    {
        wchar_t path[MAX_PATH];
        const DWORD n = GetModuleFileNameW(nullptr, path, MAX_PATH);
        if (n == 0 || n >= MAX_PATH) return {};
        return std::filesystem::path(path).parent_path();
    }

    namespace {

        // ---------------------------------------------------------------- config
        struct Config {
            std::string name = "Player";
            std::string look = "auto";          // "auto" = the look of the local player's own spawner
            bool overlay = true;
            bool nametags = true;               // partner name above their character
            bool partnerPointer = true;         // partner_pointer=0 hides the screen-edge arrow toward an off-screen partner
            bool friendlyFire = false;          // players' bullets hurt each other (the host's setting counts)
            bool sharedHideout = true;          // shared_hideout=0 starts the MULTIPLAYER toggle OFF
        };
        Config g_cfg;
        std::atomic<bool> g_hostFriendlyFire{ false };   // guest: the host's setting (NEVT_COOP_WHERE)

        std::string Trim(std::string s)
        {
            const char* ws = " \t\r\n";
            s.erase(0, s.find_first_not_of(ws));
            const size_t e = s.find_last_not_of(ws);
            if (e == std::string::npos) return {};
            s.erase(e + 1);
            return s;
        }

        void WriteDefaultConfig(const std::filesystem::path& path)
        {
            std::ofstream f(path);
            if (!f) return;
            f << "; Psychies No Return Co-op settings. Lines starting with ; are comments.\n"
                 "; name            = shown to your partner (Player = use your Steam name)\n"
                 "; overlay         = 1 shows the co-op status, messages (also about saving), card votes and the waiting line\n"
                 "; nametags        = 1 shows both players' names above their characters in a MULTIPLAYER run\n"
                 "; partner_pointer = 1 shows an arrow, name and distance toward your partner when they are off screen\n"
                 "; friendlyfire    = 1 lets your shots hurt your partner (the host's setting counts for both)\n"
                 "; shared_hideout  = 1 starts the MULTIPLAYER page with SHARED HIDEOUT on\n"
                 "name=Player\n"
                 "overlay=1\n"
                 "nametags=1\n"
                 "partner_pointer=1\n"
                 "friendlyfire=0\n"
                 "shared_hideout=1\n";
        }

        void LoadConfig()
        {
            const std::filesystem::path path = GameDir() / "tlou2-coop.ini";
            std::ifstream f(path);
            if (!f) {
                WriteDefaultConfig(path);
                TO1_LOG("[coop] no tlou2-coop.ini - a new one with the default settings was written\n");
                // Apply the in-memory defaults below even when the file could not be created.
            }
            std::string line;
            while (std::getline(f, line)) {
                line = Trim(line);
                if (line.empty() || line[0] == ';' || line[0] == '#') continue;
                const size_t eq = line.find('=');
                if (eq == std::string::npos) continue;
                const std::string key = Trim(line.substr(0, eq));
                const std::string val = Trim(line.substr(eq + 1));
                if (key == "name" && !val.empty())        g_cfg.name = val.substr(0, 23);
                else if (key == "look" && !val.empty())   g_cfg.look = val.substr(0, 39);
                else if (key == "overlay")                g_cfg.overlay = (val != "0");
                else if (key == "nametags")               g_cfg.nametags = (val != "0");
                else if (key == "partner_pointer")        g_cfg.partnerPointer = (val != "0");
                else if (key == "friendlyfire")           g_cfg.friendlyFire = (val == "1");
                else if (key == "shared_hideout")         g_cfg.sharedHideout = (val != "0");
            }
            coop::mpmenu::SetSharedHideoutDefault(g_cfg.sharedHideout);
            TO1_LOG("[coop] settings: overlay %d, nametags %d, partner_pointer %d, friendlyfire %d, shared_hideout %d, own name %d, own look %d\n",
                g_cfg.overlay, g_cfg.nametags, g_cfg.partnerPointer, g_cfg.friendlyFire, g_cfg.sharedHideout,
                g_cfg.name != "Player", g_cfg.look != "auto");
        }

        // ---------------------------------------------------------------- safe memory reads
        // Everything below walks engine memory we only partly understand. An access violation
        // must never happen at all: the game's crash reporter (crs-client) takes the fault
        // before our __except sees it and the process dies. So every address is checked with
        // VirtualQuery first (committed, readable, not a guard page) -- SafeRW (safe-mem.hpp) stays
        // only as a second line for pages freed between the check and the read.
        // share only page metadata between successive coop ticks. Keep
        // off-tick reads and all write validation on the thread-local table.
        frame::TickReadCache g_tickReadCache;
        thread_local frame::TickReadCache::Lease* g_tickReads = nullptr;
        bool Readable(uintptr_t addr, size_t n, bool write = false)
        {
            if (addr < 0x10000 || addr > 0x7FFFFFFFFFFFull || n == 0) return false;
            if (n > 0x800000000000ull - addr) return false;
            thread_local frame::Regions local;
            auto& regions = !write && g_tickReads ? g_tickReads->Reads(local) : local;
            const uintptr_t end = addr + n;
            if (regions.Has(addr, end, write, GetTickCount64())) return true;

            uintptr_t cur = addr;
            while (cur < end) {
                MEMORY_BASIC_INFORMATION mbi{};
                SIZE_T queried = 1;
                if (const DWORD prot = ResidentProtect(cur)) {   // VirtualQuery cost 2.3 ms a call here
                    mbi.BaseAddress = reinterpret_cast<void*>(cur & ~uintptr_t{ 0xFFF });
                    mbi.RegionSize = 0x1000;
                    mbi.State = MEM_COMMIT;
                    mbi.Protect = prot;
                }
                else {
                    queried = VirtualQuery(reinterpret_cast<const void*>(cur), &mbi, sizeof(mbi));
                }
                if (!queried) return false;
                if (mbi.State != MEM_COMMIT) return false;
                const DWORD p = mbi.Protect;
                if (p & (PAGE_GUARD | PAGE_NOACCESS)) return false;
                const DWORD readMask = PAGE_READONLY | PAGE_READWRITE | PAGE_WRITECOPY |
                    PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE | PAGE_EXECUTE_WRITECOPY;
                const DWORD writeMask = PAGE_READWRITE | PAGE_WRITECOPY | PAGE_EXECUTE_READWRITE | PAGE_EXECUTE_WRITECOPY;
                if (!(p & (write ? writeMask : readMask))) return false;
                const uintptr_t regionEnd = reinterpret_cast<uintptr_t>(mbi.BaseAddress) + mbi.RegionSize;
                if (regionEnd <= cur) return false;
                regions.Add(reinterpret_cast<uintptr_t>(mbi.BaseAddress), regionEnd, (p & writeMask) != 0);
                cur = regionEnd;
            }
            return true;
        }

        bool SafeRead(uintptr_t addr, void* out, size_t n)
        {
            return Readable(addr, n) && SafeRW(addr, out, n, false);
        }

        bool SafeWrite8(uintptr_t addr, uint8_t v)
        {
            return Readable(addr, 1, true) && SafeRW(addr, &v, 1, true);
        }

        bool PlausiblePtr(uintptr_t p) { return p >= 0x10000 && p <= 0x7FFFFFFFFFFFull && (p & 7) == 0; }

        // Reads a NUL-terminated asset-style name ("npc-dina-03", "ellie_backpack"): 3..95 chars of
        // [a-z0-9-_.]. Anything else is treated as "not a name".
        bool ReadName(uintptr_t addr, std::string& out)
        {
            char buf[96];
            if (!SafeRead(addr, buf, sizeof(buf))) {
                // the string may sit near the end of a page: retry short
                if (!SafeRead(addr, buf, 32)) return false;
                buf[31] = 0;
            }
            size_t n = 0;
            for (; n < sizeof(buf); ++n) {
                const char c = buf[n];
                if (c == 0) break;
                const bool ok = (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '-' || c == '_' || c == '.';
                if (!ok) return false;
            }
            if (n < 3 || n >= sizeof(buf)) return false;
            out.assign(buf, n);
            return true;
        }

        std::string SpawnerArtGroup(uintptr_t sp)
        {
            uintptr_t p = 0; std::string s;
            if (SafeRead(sp + offsetof(Spawner, m_artGroup), &p, sizeof(p)) && ReadName(p, s)) return s;
            return {};
        }

        StringId64 SpawnerProcessType(uintptr_t sp)
        {
            StringId64 t = 0;
            SafeRead(sp + offsetof(Spawner, m_processType), &t, sizeof(t));
            return t;
        }

        // ---- Spawner tables (read from the exe, build 4188655) --------------------------------
        // get-spawner -> FUN_141c45f00(sid): a 32-entry cache, else engine component #6 (the level
        // manager) -> FUN_141a52200, which walks the manager's level array ([mgr+0x1E0], u32 count at
        // [mgr+0x1D8]) and asks each level FUN_141e9f780 -> FUN_14207a310. Per level, the level data
        // [level+0x100] holds every spawner of the level: Spawner** at +0x08, int count at +0x10
        // (plus a sorted {sid, spawner} index at +0x138 / +0x140). A spawner's name hash is at
        // +0x38 (that is what spawn-entity-at-with-look looks up), a second hash at +0x48.
        constexpr uintptr_t kMgrLvlArr = 0x1E0, kMgrLvlCount = 0x1D8;   // component #6
        constexpr uintptr_t kMgrLevels = 0x310, kMgrCount = 0x918;      // the FUN_1417ac5d0 view (fallback)
        constexpr uint32_t  kMaxLevels = 0x200;
        constexpr uintptr_t kLvlSpawnData = 0x100, kSdArray = 0x08, kSdCount = 0x10;
        constexpr uintptr_t kSpNameSid = 0x38;

        uintptr_t ReadPtr(uintptr_t a) { uintptr_t v = 0; return (SafeRead(a, &v, 8) && PlausiblePtr(v)) ? v : 0; }

        // ---- level manager capture (fallback) -------------------------------------------------
        // FUN_1417ac5d0(levelMgr, ...) is called for every level-placed process the game spawns;
        // remembering its rcx gives the manager even if the component table read fails.
        constexpr uint32_t kRvaLookupAllLevels = 0x17AC5D0;
        SafetyHookInline g_hkLookupAllLevels;
        volatile uintptr_t g_capturedMgr = 0;

        uint8_t __fastcall hk_LookupAllLevels(uintptr_t mgr, uint64_t id, uintptr_t* outLevel, uintptr_t* outA, uintptr_t* outEnt)
        {
            boot::AwaitHook<g_hkLookupAllLevels>();
            if (mgr) g_capturedMgr = mgr;
            return g_hkLookupAllLevels.unsafe_fastcall<uint8_t>(mgr, id, outLevel, outA, outEnt);
        }

        void InstallLevelMgrCapture()
        {
            boot::Install<g_hkLookupAllLevels>(reinterpret_cast<void*>(g_base + kRvaLookupAllLevels),
                reinterpret_cast<void*>(hk_LookupAllLevels));
            to1log::Hook("level list", static_cast<bool>(g_hkLookupAllLevels));
        }

        void ReadLevelArray(uintptr_t arr, uint32_t n, std::vector<uintptr_t>& out)
        {
            for (uint32_t i = 0; i < n && i < kMaxLevels; ++i)
                if (const uintptr_t l = ReadPtr(arr + i * 8)) out.push_back(l);
        }

        // Every loaded level, preferring the exact list get-spawner itself walks.
        void LoadedLevels(std::vector<uintptr_t>& out, bool verbose = false)
        {
            const uintptr_t comp6 = reinterpret_cast<uintptr_t>(engine::GetEngineComponent(6));
            if (PlausiblePtr(comp6)) {
                uint32_t n = 0;
                const uintptr_t arr = ReadPtr(comp6 + kMgrLvlArr);
                if (arr && SafeRead(comp6 + kMgrLvlCount, &n, 4) && n > 0 && n <= kMaxLevels) {
                    ReadLevelArray(arr, n, out);
                    if (verbose) TO1_LOG("[coop] level manager (component 6) %p: %u levels\n", reinterpret_cast<void*>(comp6), n);
                    return;
                }
                if (verbose) TO1_LOG("[coop] component 6 %p: no level array (arr=%p n=%u)\n",
                    reinterpret_cast<void*>(comp6), reinterpret_cast<void*>(arr), n);
            }
            if (const uintptr_t mgr = g_capturedMgr) {
                uint32_t n = 0;
                if (SafeRead(mgr + kMgrCount, &n, 4) && n > 0 && n <= (kMgrCount - kMgrLevels) / 8) {
                    ReadLevelArray(mgr + kMgrLevels, n, out);
                    if (verbose) TO1_LOG("[coop] level manager (captured) %p: %u levels\n", reinterpret_cast<void*>(mgr), n);
                }
            }
        }

        // All spawners of one level.
        void LevelSpawners(uintptr_t level, std::vector<uintptr_t>& out)
        {
            const uintptr_t sd = ReadPtr(level + kLvlSpawnData);
            if (!sd) return;
            const uintptr_t arr = ReadPtr(sd + kSdArray);
            int32_t n = 0;
            if (!arr || !SafeRead(sd + kSdCount, &n, 4) || n <= 0 || n > 100000) return;
            for (int32_t i = 0; i < n; ++i)
                if (const uintptr_t sp = ReadPtr(arr + static_cast<uintptr_t>(i) * 8)) out.push_back(sp);
        }

        StringId64 SpawnerSid(uintptr_t sp) { StringId64 v = 0; SafeRead(sp + kSpNameSid, &v, 8); return v; }

        // The readable name, if the spawner keeps one (Twelve Weeks' layout puts a char* at +0x50).
        std::string SpawnerName(uintptr_t sp)
        {
            uintptr_t p = 0; std::string s;
            if (SafeRead(sp + offsetof(Spawner, m_spawnerName), &p, 8) && p >= 0x10000 && p <= 0x7FFFFFFFFFFFull && ReadName(p, s)) return s;
            return {};
        }

        struct SpawnerInfo { uintptr_t sp; StringId64 sid; std::string name; StringId64 type; std::string art; };

        void CollectSpawners(std::vector<SpawnerInfo>& out, bool verbose)
        {
            std::vector<uintptr_t> levels;
            LoadedLevels(levels, verbose);
            for (uintptr_t lvl : levels) {
                std::vector<uintptr_t> sps;
                LevelSpawners(lvl, sps);
                for (uintptr_t sp : sps)
                    out.push_back({ sp, SpawnerSid(sp), SpawnerName(sp), SpawnerProcessType(sp), SpawnerArtGroup(sp) });
            }
            if (verbose) TO1_LOG("[coop] %zu spawners in %zu levels\n", out.size(), levels.size());
        }

        // The name behind a hash. This build ships no name table, so it is always nullptr.
        const char* SidName(StringId64 sid)
        {
            const char* s = NdGameSdk::Sidbase::StringIdToStringInternal(sid);
            return (s && s[0] != '#') ? s : nullptr;
        }

        // NPC spawners: level designers name them "npc-..." and they share one process type
        // (0x99ABC3A158822080 in the Seattle levels). The type is learned from the "npc-" names
        // so other chapters work too. Human NPCs come first (closest skeleton to the player).
        bool IsInfectedArt(const std::string& a)
        {
            static const char* kInf[] = { "infected", "clicker", "runner", "stalker", "shambler", "bloater", "rattler", "dog" };
            for (const char* k : kInf) if (a.find(k) != std::string::npos) return true;
            return false;
        }

        void PuppetSpawnerCandidates(std::vector<SpawnerInfo>& out)
        {
            // No Return (Hideout and encounters): only the streamed Lev buddy spawner, never an
            // npc-* spawner. Encounter waves are multi-spawn copies of the npc-* spawners: a failed
            // spawn on one disables it for good, a good one uses up a wave copy index.
            if (coop::InNoReturn()) {
                static bool s_missLogged = false;
                // the engine's own get-spawner (32-entry cache, then a binary search of each level's sorted spawner index:
                // exe+1C45F00 -> 1A52200 -> 1E9F780) instead of reading every spawner of every loaded level (CollectSpawnersNamed):
                // that walk froze the arrival frame 35-207 ms on EVERY partner / companion copy spawn on both PCs (2-PC: in all 28
                // [perf-mod] windows with a worst frame > 50 ms, host and client), while get-spawner of the same name on the same frame (Hideout
                // buddy spawner check) took < 1 ms. SPAWN_ENTITY finds its spawner by the same lookup, so this is the one it spawns from.
                const uintptr_t sp = reinterpret_cast<uintptr_t>(ENTITY::GET_SPAWNER("c-lev-1"));
                constexpr StringId64 kLevType = 0x2515A219B8A23774ULL;
                if (sp && sp != static_cast<uintptr_t>(-1)) {      // -1 = the get-spawner symbol itself is missing (as HasHideoutBuddySpawner)
                    const SpawnerInfo s{ sp, SpawnerSid(sp), SpawnerName(sp), SpawnerProcessType(sp), SpawnerArtGroup(sp) };
                    if (s.sid && s.name == "c-lev-1" && s.type == kLevType) out.push_back(s);
                }
                if (out.empty()) {
                    if (!s_missLogged) TO1_LOG("[partner] the game has no body for the partner's copy here yet\n");
                    s_missLogged = true;
                    return;
                }
                s_missLogged = false;
                return;
            }
            // Only HUMAN NPC spawners, ever. A dog or infected spawner given a human look puts a
            // human skeleton's joint indices on a dog body and crashes the engine's joint code
            // (seen with "npc-res-dog-on-leash-*", the first "npc-" spawner in Hillcrest).
            // The human NPC type is the most common process type among "npc-" spawners whose art
            // group names a person; spawners with an empty art group are skipped (no way to tell).
            std::vector<SpawnerInfo> all;
            CollectSpawners(all, false);
            auto isPersonArt = [](const std::string& a) {
                if (a.empty() || IsInfectedArt(a)) return false;
                static const char* kPerson[] = { "militia", "scar", "wlf", "seraph", "male", "female", "human" };
                for (const char* k : kPerson) if (a.find(k) != std::string::npos) return true;
                return false;
            };
            std::vector<std::pair<StringId64, int>> votes;
            for (const SpawnerInfo& s : all) {
                if (!s.type || s.name.rfind("npc-", 0) != 0 || !isPersonArt(s.art)) continue;
                bool found = false;
                for (auto& v : votes) if (v.first == s.type) { ++v.second; found = true; }
                if (!found) votes.push_back({ s.type, 1 });
            }
            StringId64 humanType = 0; int best = 0;
            for (auto& v : votes) if (v.second > best) { best = v.second; humanType = v.first; }
            if (!humanType) {
                // Fallback (Seattle's open-world hub loads only infected NPC spawners): borrow a
                // humanoid INFECTED spawner. Infected are humans underneath, so a human look fits
                // their skeleton; dogs and the big / deformed ones (clicker, bloater, shambler,
                // rat king, stalker) have other skeletons and are never used. The puppet's AI is
                // switched off right after the spawn either way.
                std::vector<std::pair<StringId64, int>> infVotes;
                for (const SpawnerInfo& s : all) {
                    if (!s.type || s.name.rfind("npc-", 0) != 0) continue;
                    if (s.name.find("inf") == std::string::npos && !IsInfectedArt(s.art)) continue;
                    bool found = false;
                    for (auto& v : infVotes) if (v.first == s.type) { ++v.second; found = true; }
                    if (!found) infVotes.push_back({ s.type, 1 });
                }
                StringId64 infType = 0; int infBest = 0;
                for (auto& v : infVotes) if (v.second > infBest) { infBest = v.second; infType = v.first; }
                // (not "horse": the Sea Horse Hotel names all of Seattle's hub infected "npc-sea-horse-hotel-...")
                static const char* kNotHumanoid[] = { "dog", "clicker", "bloater", "shambler", "rat-king", "ratking", "stalker" };
                for (const SpawnerInfo& s : all) {
                    if (!s.sid || !infType || s.type != infType || s.name.rfind("npc-", 0) != 0) continue;
                    bool bad = false;
                    for (const char* k : kNotHumanoid) bad |= (s.name.find(k) != std::string::npos || s.art.find(k) != std::string::npos);
                    if (!bad) out.push_back(s);
                }
                TO1_LOG("[partner] the level has no human character to make the copy from - %zu infected ones are left\n", out.size());
                return;
            }

            for (const SpawnerInfo& s : all)
                if (s.sid && s.type == humanType && s.name.rfind("npc-", 0) == 0 && isPersonArt(s.art) &&
                    !IsInfectedArt(s.name) && s.name.find("dog") == std::string::npos)
                    out.push_back(s);
        }

        // ---------------------------------------------------------------- guest save block
        // A joined partner plays the HOST's chapter, so any save it writes would overwrite its own
        // campaign progress. Every save request (checkpoints, manual saves, settings) runs through
        // exe 0x141e38290(req): it starts the writer on [req+0x108], waits for it, and returns the
        // writer's status ([[req+0x108]+0x14], 0 = OK, negative = SCE error). While blocked, the
        // writer is never started: the status is set to 0 and 0 returned, so the game carries on
        // as after a normal save. Runs on the save thread, hence the atomics.
        constexpr uint32_t kRvaSaveRequest = 0x1E38290;
        SafetyHookInline g_hkSaveRequest;
        std::atomic<bool> g_blockSaves{ false };
        std::atomic<int>  g_savesBlocked{ 0 };

        // exe+1E38290 is NOT the first writer. The save job (exe+1E37220, op 1) first calls
        // SaveWorker::WriteToGameData exe+1E3A110 (exe+1E3731A): it writes <user>/gamedata/<slot>.save and
        // .save-backup itself (count = [exe+37EC998] = 2, never changed) and on success SKIPS exe+1E38290. The load
        // (exe+1E37699) and the save-list pass (exe+1E37965) copy that file into savedata, so it is what the game
        // boots with. After a save the job also writes the slot's gamedata pd*.bin / nr.bin note (exe+1E39ED0).
        // While blocked both are skipped; WriteToGameData answers "not written", so the job goes on to exe+1E38290
        // (blocked below, status 0) and ends like a normal save.
        constexpr uint32_t kRvaWriteGameData = 0x1E3A110;
        constexpr uint32_t kRvaSaveNote = 0x1E39ED0;
        SafetyHookInline g_hkWriteGameData, g_hkSaveNote;

        uint32_t __fastcall hk_SaveRequest(uintptr_t req)
        {
            if (SavesBlocked()) {   // was g_blockSaves only
                int slot = -1;
                SafeRead(req + 0x14, &slot, 4);
                const uintptr_t writer = ReadPtr(req + 0x108);
                if (writer) {
                    uint32_t ok = 0;
                    if (Readable(writer + 0x14, 4, true)) SafeRW(writer + 0x14, &ok, 4, true);
                }
                const auto nBlocked = g_savesBlocked.fetch_add(1, std::memory_order_relaxed) + 1;
                if (nBlocked <= 3 || nBlocked % 100 == 0)   // was one line per request (48 in one session)
                    TO1_LOG("[save] kept off your own save (%d so far): saving is off in the host's run\n", static_cast<int>(nBlocked));
                return 0;
            }
            return g_hkSaveRequest.unsafe_fastcall<uint32_t>(req);
        }

        // bool WriteToGameData(job, slot, story*, buffer, length) - nothing written while blocked
        bool __fastcall hk_WriteGameData(uintptr_t job, int slot, void* story, void* buf, int len)
        {
            if (SavesBlocked()) {
                static std::atomic<int> s_skipped{ 0 };
                const int n = s_skipped.fetch_add(1, std::memory_order_relaxed) + 1;
                if (n <= 3 || n % 100 == 0)
                    TO1_LOG("[save] progress data not written (%d so far): saving is off in the host's run\n", n);
                return false;   // "not written": the job calls exe+1E38290 next (blocked, counted there)
            }
            return g_hkWriteGameData.unsafe_fastcall<bool>(job, slot, story, buf, len);
        }

        // void SaveNote(story*, slot, info*) - the gamedata note of a save that was not written
        void __fastcall hk_SaveNote(void* story, int slot, void* info)
        {
            if (SavesBlocked()) return;
            g_hkSaveNote.unsafe_fastcall<void>(story, slot, info);
        }

        // inline hook only on the exact 1.6.0 prologue (SaveBlockReady() needs all three)
        bool HookIfMatches(SafetyHookInline& hk, uint32_t rva, const uint8_t (&expect)[16], void* fn, const char* what)
        {
            const uintptr_t f = g_base + rva;
            if (!Readable(f, sizeof(expect)) || memcmp(reinterpret_cast<const void*>(f), expect, sizeof(expect)) != 0) {
                to1log::Hook(what, false);
                return false;
            }
            hk = safetyhook::create_inline(reinterpret_cast<void*>(f), fn);
            to1log::Hook(what, static_cast<bool>(hk));
            return static_cast<bool>(hk);
        }

        void InstallSaveBlock()
        {
            static const uint8_t kExpect[16] = { 0x40, 0x53, 0x48, 0x83, 0xEC, 0x20, 0x48, 0x8B, 0xD9, 0x48, 0x8B, 0x89, 0x08, 0x01, 0x00, 0x00 };
            const uintptr_t f = g_base + kRvaSaveRequest;
            if (!Readable(f, sizeof(kExpect)) || memcmp(reinterpret_cast<const void*>(f), kExpect, sizeof(kExpect)) != 0) {
                to1log::Hook("save protection", false);
                return;
            }
            g_hkSaveRequest = safetyhook::create_inline(reinterpret_cast<void*>(f), reinterpret_cast<void*>(hk_SaveRequest));
            to1log::Hook("save protection", static_cast<bool>(g_hkSaveRequest));
            // push rbp/rbx/rsi/rdi/r12..r15, lea rbp (no RIP-relative bytes)
            static const uint8_t kWriteGameData[16] = { 0x40, 0x55, 0x53, 0x56, 0x57, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x8D, 0xAC };
            // mov [rsp+8],rbx; mov [rsp+10h],rsi; push rbp/rdi/r14; lea rbp
            static const uint8_t kSaveNote[16] = { 0x48, 0x89, 0x5C, 0x24, 0x08, 0x48, 0x89, 0x74, 0x24, 0x10, 0x55, 0x57, 0x41, 0x56, 0x48, 0x8D };
            HookIfMatches(g_hkWriteGameData, kRvaWriteGameData, kWriteGameData, reinterpret_cast<void*>(hk_WriteGameData), "gamedata save block");
            HookIfMatches(g_hkSaveNote, kRvaSaveNote, kSaveNote, reinterpret_cast<void*>(hk_SaveNote), "gamedata note block");
        }

        // ---------------------------------------------------------------- No Return seed (NR1c)
        // The run's random numbers come from one state object (exe 0x144162cd0, build 4188655):
        // the primary seed sits at +0x72CC (rogue-get-primary-seed reads it, unless a custom
        // run's override seed is active), and per-category generators (0x150-byte entries at
        // +0x72F0, count +0x7300) are seeded from it. Both setters below are what the
        // rogue-set-prng-seed / rogue-set-prng-category-seed natives call.
        //  - Every call is logged with the caller, to see when a new run picks its seed.
        constexpr uint32_t kRvaRogue = 0x4162CD0;                  // that object, the RogueManager
        constexpr uint32_t kRvaRogueSetSeed = 0x104BF60;           // (state*, u32 seed)
        constexpr uint32_t kRvaRogueSetCategorySeed = 0x104BE60;   // (state*, u64 category, u32 seed)
        SafetyHookInline g_hkRogueSetSeed, g_hkRogueSetCategorySeed;
        std::atomic<int> g_seedLogs{ 0 };
        bool PrngCategory(uint64_t category, uint32_t& seed, uint32_t& draws)
        {
            return encvote::FindCategory(g_base + kRvaRogue, category, [](uintptr_t a, void* out, size_t n) { return SafeRW(a, out, n, false); }, seed, draws);
        }
        // The host's START seed; it wins over the game's own seed.
        // Cleared when the Steam lobby is left, not only when the session stops.
        std::atomic<uint32_t> g_coopNrSeed{ 0 };
        bool g_guestRunActive = false;                    // guest: armed the moment START is taken
        bool g_guestRunInMemory = false;                  // guest: the host's run may still be in memory (outlives the lobby, see coop::Tick)
        bool g_ownSetup = false;                         // the last setup was our own pick, not a host's START

        uint8_t g_coopNrDiff = 0xFF;
        bool g_nrDiffApplied = false;
        bool g_nrHostKick = false;                         // one auto-host per visit to the run

        // native stat-value? returns a VM result slot, not the saved
        // stat. Override only guest board predicates between run setup and
        // the post-generation category seeds. Never change the profile store.
        SafetyHookInline g_boardStatHook;
        std::atomic<uint32_t> g_boardRules{0}, g_boardChanges{0};
        std::atomic<uint64_t> g_boardDeadline{0};
        uint64_t* __fastcall BoardStatRead(uint64_t* out, int argc, const uint64_t* args)
        {
            const uint32_t rules = g_boardRules.load(std::memory_order_relaxed);
            const bool active = (rules & encvote::kGenerating) && argc == 1 && args && GetTickCount64() < g_boardDeadline.load();
            const uint64_t key = active ? args[0] : 0;
            auto* result = g_boardStatHook.fastcall<uint64_t*>(out, argc, args);
            if (argc == 1 && args && result && result == out)   // character unlock keys, MULTIPLAYER setup only
                *out = coop::nrunlock::StatValue(args[0], *out);
            if (active && result && result == out) {
                const auto value = encvote::BoardStat(rules, key, *out);
                if (value != *out) {
                    *out = value;
                    ++g_boardChanges;
                }
            }
            if (argc == 1 && args && result && result == out)   // 'rogue-cheat-mod-ever-enabled reads 1 when gated
                *out = coop::nrgate::StatValue(args[0], *out, coop::nrgate::CheatOverrideOn() || coop::nrunlock::Active());   // live, no 1-frame gap (Active implies !InNoReturn)
            return result;
        }

        // rogue-get-player-character. Our own character, except for the one question that picks the cards (encvote::DealAsk).
        constexpr uint32_t kRvaRogueCharacter = 0x104FB90;   // a VM native: (result*, argc, args*)
        SafetyHookInline g_hkRogueCharacter;
        encvote::DealAsk g_dealAsk;
        uint32_t CardDraws() { uint32_t seed = 0, draws = 0; PrngCategory(encvote::kCardDraws, seed, draws); return draws; }
        uint64_t* __fastcall hk_RogueCharacter(uint64_t* out, int argc, const uint64_t* args)
        {
            auto* result = g_hkRogueCharacter.unsafe_fastcall<uint64_t*>(out, argc, args);
            if (result && result == out && g_dealAsk.IsPicker(GetCurrentThreadId(), CardDraws)) {
                const auto ours = static_cast<int32_t>(*out), host = coop::link::PeerCharacter();
                const int32_t use = encvote::DealCharacter(g_boardRules.load(), host, ours);
                *out = static_cast<uint64_t>(static_cast<int64_t>(use));
                TO1_LOG("[board] the cards are dealt for character %d (the host's %d, ours %d)\n", use, host, ours);
            }
            return result;
        }

        uint64_t __fastcall hk_RogueSetSeed(uintptr_t state, uint32_t seed)
        {
            const unsigned long long caller = reinterpret_cast<uintptr_t>(_ReturnAddress()) - g_base;
            uint32_t use = seed;
            if (caller == 0x104DE23 && ((g_boardRules.load() >> 16) & 1)) {   // also the seeding right before the deal: a slow load must not use the time up
                g_boardDeadline.store(GetTickCount64() + 120000);
                g_boardRules.fetch_or(encvote::kGenerating);
            }
            if (caller == 0x104DE23) g_dealAsk.Seeded(g_boardRules.load(), GetCurrentThreadId());
            if (const uint32_t coopSeed = g_coopNrSeed.load(std::memory_order_relaxed)) use = coopSeed;
            if (g_seedLogs.fetch_add(1) < 60) {
                if (use != seed) TO1_LOG("[run] seed %08X (the game had drawn %08X)\n", use, seed);
                else TO1_LOG("[run] seed %08X (the game's own)\n", seed);
            }
            return g_hkRogueSetSeed.unsafe_fastcall<uint64_t>(state, use);
        }

        // the same wave enemy gets the same look on both PCs. c-spawn-npc(.., 1) sets SpawnInfo+0x219 bit 2: the
        // look is then seeded with the spawn point (random per PC), and Npc::ResolveLook redraws up to 12 times against a
        // list of recent and living looks (its state differs per PC). With the bit off for this one call the first draw stands.
        constexpr uint32_t kRvaNpcResolveLook = 0x509190;   // (npc, result*, spawn params, look SID), vtable slot +0x278 of every Npc class
        SafetyHookInline g_hkNpcResolveLook;
        std::atomic<uint64_t> g_waveLookSeed{ 0 };          // this encounter's 'rng-wave-composition seed | bit 32 = known
        std::atomic<bool> g_waveLookOn{ false };            // in a co-op No Return run, set every frame

        void __fastcall hk_NpcResolveLook(uintptr_t npc, void* result, uintptr_t params, uint64_t look)
        {
            const uint64_t seed = g_waveLookSeed.load(std::memory_order_relaxed);
            const uintptr_t info = seed && g_waveLookOn.load(std::memory_order_relaxed) ? Rd<uintptr_t>(npc + 0x35D0) : 0;
            const uintptr_t spawner = info ? Rd<uintptr_t>(params + 0x70) : 0;
            const uint64_t spSid = spawner ? Rd<uint64_t>(spawner + 0x58) : 0;
            const uint8_t flags = spSid ? Rd<uint8_t>(info + 0x219) : 0;
            if (!(flags & 4)) return g_hkNpcResolveLook.unsafe_fastcall<void>(npc, result, params, look);
            *reinterpret_cast<uint64_t*>(npc + 0x188) = coop::wavecopy::WaveLookSeed(spSid, Rd<int32_t>(params + 0x98), static_cast<uint32_t>(seed));
            *reinterpret_cast<uint8_t*>(info + 0x219) = flags & ~4;
            g_hkNpcResolveLook.unsafe_fastcall<void>(npc, result, params, look);
            *reinterpret_cast<uint8_t*>(info + 0x219) |= 4;
        }

        // c-spawn-npc(npc spawner, place, ..): a wave enemy the game would bring in next to our partner comes in at one of
        // g_wavePlaces instead (TickWavePlaces). Every other call passes untouched.
        constexpr uint32_t kRvaSpawnNpc = 0x6295A0;         // a VM native: (result*, argc, args*, ctx)
        SafetyHookInline g_hkSpawnNpc;
        std::mutex g_wavePlacesLock;
        std::vector<coop::wavecopy::SpawnSpot> g_waveSpots;   // every place of the wave manager
        std::vector<uint64_t> g_wavePlaces;                   // the ones this wave may use (empty: the game's own pick)

        uint64_t* __fastcall hk_SpawnNpc(uint64_t* out, int argc, const uint64_t* args, uint64_t ctx)
        {
            uint64_t moved[8];
            if (argc >= 2 && argc <= 8 && args) {
                std::lock_guard<std::mutex> lk(g_wavePlacesLock);
                const uint64_t pick = args[1], to = coop::wavecopy::WavePlace(pick, g_waveSpots, g_wavePlaces);
                if (to != pick) {
                    std::copy_n(args, argc, moved);
                    moved[1] = to;
                    args = moved;
                    static int s_logs = 0;
                    const auto metres = [](uint64_t sid) { for (const auto& s : g_waveSpots) if (s.sid == sid) return s.nearest; return -1.0f; };
                    if (++s_logs <= 60 || s_logs % 50 == 0)
                        TO1_LOG("[enemies] a wave enemy's place was in the partner's region or view, %.0f m from the nearer player -> it comes in at another, %.0f m (#%d)\n",
                            metres(pick), metres(to), s_logs);
                }
            }
            return g_hkSpawnNpc.unsafe_fastcall<uint64_t*>(out, argc, args, ctx);
        }

        // is-on-screen?(point, radius): the bosses bring reinforcements in where the host doesn't look, and asked nobody else.
        constexpr uint32_t kRvaOnScreen = 0xD4BF60;         // a VM native: (result*, argc, args*, ctx)
        SafetyHookInline g_hkOnScreen;
        coop::wavecopy::PartnerView g_bossView;               // under g_wavePlacesLock, TickBossView
        coop::wavecopy::PartnerHold g_bossHold;

        uint64_t* __fastcall hk_OnScreen(uint64_t* out, int argc, const uint64_t* args, uint64_t ctx)
        {
            uint64_t* const r = g_hkOnScreen.unsafe_fastcall<uint64_t*>(out, argc, args, ctx);
            float at[3];
            if (out && !*out && argc >= 1 && args && SafeRW(static_cast<uintptr_t>(args[0]), at, sizeof at, false)) {
                std::lock_guard<std::mutex> lk(g_wavePlacesLock);
                if (g_bossHold.Hold(GetTickCount64(), coop::wavecopy::PartnerSees(g_bossView, at))) *out = 1;
            }
            return r;
        }

        uint64_t __fastcall hk_RogueSetCategorySeed(uintptr_t state, uint64_t category, uint32_t seed)
        {
            if (category == 0x7DD172077595EB73ull) g_waveLookSeed.store((1ull << 32) | seed, std::memory_order_relaxed);
            if (g_boardRules.load() && encvote::BoardSeeded(category)) {
                const auto rules = g_boardRules.exchange(0);
                g_dealAsk.Done();
                TO1_LOG("[board] encounter board made with the host's rules %05X, %u of our own unlocks corrected\n", rules & 0x1ffffu, g_boardChanges.load());
            }
            return g_hkRogueSetCategorySeed.unsafe_fastcall<uint64_t>(state, category, seed);
        }

        void InstallRogueSeedHooks()
        {
            constexpr uint8_t statSig[] = { 0x48,0x89,0x5c,0x24,0x10,0x48,0x89,0x7c,0x24,0x18,0x41,0x56,0x48,0x83,0xec,0x20 };
            auto* stat = reinterpret_cast<void*>(g_base + 0x1C5B850);
            if (Readable(g_base + 0x1C5B850, sizeof statSig) && !memcmp(stat, statSig, sizeof statSig))
                g_boardStatHook = safetyhook::create_inline(stat, reinterpret_cast<void*>(BoardStatRead));
            to1log::Hook("encounter board rules", static_cast<bool>(g_boardStatHook));
            static const uint8_t kSeed[10] = { 0x48, 0x89, 0x5C, 0x24, 0x08, 0x57, 0x48, 0x83, 0xEC, 0x20 };
            static const uint8_t kCat[15] = { 0x48, 0x89, 0x5C, 0x24, 0x08, 0x48, 0x89, 0x74, 0x24, 0x10, 0x57, 0x48, 0x83, 0xEC, 0x30 };
            const uintptr_t s = g_base + kRvaRogueSetSeed, c = g_base + kRvaRogueSetCategorySeed;
            if (Readable(s, sizeof(kSeed)) && memcmp(reinterpret_cast<const void*>(s), kSeed, sizeof(kSeed)) == 0)
                g_hkRogueSetSeed = safetyhook::create_inline(reinterpret_cast<void*>(s), reinterpret_cast<void*>(hk_RogueSetSeed));
            if (Readable(c, sizeof(kCat)) && memcmp(reinterpret_cast<const void*>(c), kCat, sizeof(kCat)) == 0)
                g_hkRogueSetCategorySeed = safetyhook::create_inline(reinterpret_cast<void*>(c), reinterpret_cast<void*>(hk_RogueSetCategorySeed));
            to1log::Hook("run seed", g_hkRogueSetSeed && g_hkRogueSetCategorySeed);
            // movsxd rax,[run info +3Ch]; mov [rcx],rax; mov rax,rcx; ret; int3 x2
            static const uint8_t kChar[16] = { 0x48, 0x63, 0x05, 0x75, 0x31, 0x11, 0x03, 0x48, 0x89, 0x01, 0x48, 0x8B, 0xC1, 0xC3, 0xCC, 0xCC };
            HookIfMatches(g_hkRogueCharacter, kRvaRogueCharacter, kChar, reinterpret_cast<void*>(hk_RogueCharacter), "encounter board character");
            // mov [rsp+20h],rbx; push rbp/rsi/rdi/r12..r15 (no RIP-relative bytes)
            static const uint8_t kLook[16] = { 0x48, 0x89, 0x5C, 0x24, 0x20, 0x55, 0x56, 0x57, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57 };
            HookIfMatches(g_hkNpcResolveLook, kRvaNpcResolveLook, kLook, reinterpret_cast<void*>(hk_NpcResolveLook), "enemy look seed");
            // push rbp/rbx/rsi/rdi/r12..r15, lea rbp (no RIP-relative bytes)
            static const uint8_t kSpawn[16] = { 0x40, 0x55, 0x53, 0x56, 0x57, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x8D, 0xAC };
            HookIfMatches(g_hkSpawnNpc, kRvaSpawnNpc, kSpawn, reinterpret_cast<void*>(hk_SpawnNpc), "wave spawn places");
            static const uint8_t kOnScreen[16] = { 0x40, 0x53, 0x48, 0x81, 0xEC, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x05, 0xC8, 0xD2, 0xB3, 0x02 };
            HookIfMatches(g_hkOnScreen, kRvaOnScreen, kOnScreen, reinterpret_cast<void*>(hk_OnScreen), "boss reinforcements");
        }

        // ---------------------------------------------------------------- session control
        float g_lastSpawnTry = -100.0f;
        int   g_spawnFails = 0;
        bool  g_partnerLookWait = false;   // the last partner spawn waited for its look to stream (not a failure)
        float g_clock = 0.0f;
        bool  g_hooksOn = false;

        int   g_guestOwnDifficulty = -1;               // our difficulty before matching the host's
        void Flash(const char* msg, bool anywhere = false);

        void EnsureLocalIdentity()
        {
            // "Player" (the default) -> the Steam name, so the partner sees who they joined.
            const bool useSteamName = (g_cfg.name == "Player") && net::steam::Available();
            net::session::SetLocalName(useSteamName ? net::steam::MyName() : g_cfg.name.c_str());

            std::string look = g_cfg.look;
            if (look == "auto") {
                if (coop::InNoReturn()) {
                    const auto sid = DC::Call<"rogue-get-player-character-look">();
                    const uint64_t raw = sid == ~0ull ? 0 : sid;
                    const char* named = SidName(raw);
                    if (named && named[0]) {
                        look = named;
                    } else if (raw != 0) {
                        // sidbase.bin is missing, so the hash has no name. "#"+16 hex
                        // fits RosterEntry::look and does not change the protocol.
                        char hex[24];
                        snprintf(hex, sizeof(hex), "#%016llX", static_cast<unsigned long long>(raw));
                        look = hex;
                    } else {
                        look = coop::LocalCharacterLook();
                    }
                }
                else {
                    // The current story day says whose day it is (see LocalCharacterLook).
                    look = coop::LocalCharacterLook();
                    TO1_LOG("[coop] auto look -> \"%s\"\n", look.c_str());
                }
            }
            net::session::SetLocalLook(look.c_str());
        }

        // Shared by hosting and joining from the Steam lobby: our identity, the co-op hooks
        // and fresh sync state.
        void PrepareSession()
        {
            EnsureLocalIdentity();
            net::hooks::InstallCoopHooks();
            g_hooksOn = true;
            multiplayer = true;
            g_spawnFails = 0;
            g_partnerLookWait = false;
            coop::nrlook::ResetPartnerLook();
            coop::enemies::Reset();
            coop::world::Reset();
            g_lastSpawnTry = -100.0f;
        }

        void StartSession()
        {
            // Hosting needs a loaded game (the host decides where everyone plays).
            if (!ENTITY::DOES_EXIST(SID("player"))) {
                TO1_LOG("[coop] host ignored: no player yet\n");
                return;
            }
            PrepareSession();
            TO1_LOG("[coop] hosting the session\n");
            net::session::HostGame();
            Flash("Hosting the No Return session");
        }

        // The current task, read off task-get-current's object (offsets from the task
        // probe, build 4188655): task+0x08 = task name, [task+0x120]+0x08 = parent node,
        // [task+0x120]+0x48 = the day's display name ("Ellie Day 2", "Abby Day 1", ...).
        struct TaskId { StringId64 node = 0, task = 0, day = 0; };

        bool CurrentTask(TaskId& out)
        {
            const uintptr_t t = static_cast<uintptr_t>(DC::Call<"task-get-current">());
            if (!PlausiblePtr(t)) return false;
            uint64_t task = 0;
            if (!SafeRead(t + 0x08, &task, 8) || !task) return false;
            const uintptr_t node = ReadPtr(t + 0x120);
            uint64_t nodeName = 0, day = 0;
            if (!node || !SafeRead(node + 0x08, &nodeName, 8) || !nodeName) return false;
            SafeRead(node + 0x48, &day, 8);
            out = { nodeName, task, day };
            return true;
        }

        // Scope is limited to this coop tick. Other workers and calls between
        // frames always sample live state. Cache failures for this frame only.
        struct FrameQueries;
        thread_local FrameQueries* currentQueries = nullptr;
        struct FrameQueries {
            FrameQueries* previous = currentQueries;
            frame::TickReadCache::Lease reads{g_tickReadCache};
            int player = -1, hub = -1;
            bool worldRead = false;
            StringId64 world = 0;
            FrameQueries() { currentQueries = this; g_tickReads = &reads; }
            ~FrameQueries() { currentQueries = previous; g_tickReads = previous ? &previous->reads : nullptr; }
        };
        bool FramePlayerExists() {
            if (!currentQueries) return ENTITY::DOES_EXIST(SID("player"));
            if (currentQueries->player < 0) currentQueries->player = ENTITY::DOES_EXIST(SID("player"));
            return currentQueries->player != 0;
        }

        StringId64 ReadWorld();
        StringId64 CurrentWorld() {
            if (!currentQueries) return ReadWorld();
            if (!currentQueries->worldRead) {
                currentQueries->world = ReadWorld();
                currentQueries->worldRead = true;
            }
            return currentQueries->world;
        }

        void TeleportPlayer(const Vector3& p, const Quaternion& q)
        {
            DC::Call<"send-event">(SID("teleport-player"), SID("player"),
                MEMORY::NEW_BOXED_VALUE(BoxedValueType::kBoundFrame, MEMORY::ALLOC_BOUND_FRAME(p, q)));
        }

        // Host: every 2 s while a partner is connected.
        float g_nextWhere = 0.0f;

        void TickWhereHost()
        {
            if (!net::session::IsHost()) return;
            if (!net::session::IsConnected()) return;
            if (g_clock < g_nextWhere) return;
            g_nextWhere = g_clock + 2.0f;
            TaskId id;
            if (!ENTITY::DOES_EXIST(SID("player")) || !CurrentTask(id)) return;
            CoopWhereEvent e{};
            e.node = id.node; e.task = id.task;
            const uint64_t diff = DC::Call<"get-difficulty">();
            e.difficulty = diff <= 0xFE ? static_cast<uint8_t>(diff) : 0xFF;
            e.flags = g_cfg.friendlyFire ? kCoopWhereFriendlyFire : 0;
            static uint64_t s_loggedDiff = ~0ull;
            if (diff != s_loggedDiff) { s_loggedDiff = diff; TO1_LOG("[run] the host's difficulty is %llu\n", static_cast<unsigned long long>(diff)); }
            net::session::SendEvent(NEVT_COOP_WHERE, e);
            coop::enemies::SendAliveSnapshot();          // late-join reconcile on the partner
        }

        StringId64 g_hostNode = 0;                         // the encounter the host is in (NEVT_COOP_WHERE), 0 = not told yet

        // ---------------------------------------------------------------- Steam lobby (Psychies)
        void StopSession();   // below

        // A guest in the host's Steam lobby: connect straight to the host.
        void JoinSteamHost(uint64_t host)
        {
            PrepareSession();
            TO1_LOG("[coop] connecting to the lobby's host\n");
            char line[160];
            snprintf(line, sizeof(line), "Connecting to %s...", net::steam::FriendName(host));
            Flash(line);
            net::session::JoinGameSteam(host);
        }

        void ClearNoReturnLaunch()
        {
            g_boardRules.store(0);
            g_coopNrSeed.store(0, std::memory_order_relaxed);
            g_guestRunActive = false;
            g_coopNrDiff = 0xFF;
            g_nrDiffApplied = false;
            g_nrHostKick = false;
        }

        void TickEncounterVote();
        void TickBoardMarks();
        void TickEncounterBarrier();
        void ResetBarrierSession();
        void TickSharedPause();
        void TickRunDigest();

        void SteamLobbyTick()
        {
            static bool s_wasInLobby = false;
            static bool s_wasNrLive = false;
            static bool s_nrLookLatched = false;
            const bool inLobby = coop::lobby::InLobby();
            if (s_wasInLobby && !inLobby) {
                ClearNoReturnLaunch();
                // A session started for this lobby must not stay up for the next one.
                if (net::session::IsRunning()) StopSession();
                s_wasNrLive = false;
                s_nrLookLatched = false;
            }
            s_wasInLobby = inLobby;

            uint32_t startId = 0, seed = 0;
            uint8_t diff = 0xFF;
            uint32_t boardRules = 0;
            if (coop::link::TakeStart(&startId, &seed, &diff, &boardRules)) {
                g_boardRules.store(0);
                const bool guest = !coop::lobby::IsLobbyHost();
                TO1_LOG("[run] START %u: seed %08X, difficulty %u, SHARED LOOT %s, CO-OP DIFFICULTY %s, %s\n", startId, seed, diff, coop::link::SharedLoot() ? "on" : "off",
                    coop::link::CoopDifficulty() == 0 ? "NORMAL" : coop::link::CoopDifficulty() == 1 ? "HARDER" : "HARDEST", guest ? "from the host" : "ours");
                // A difficulty the standard buttons don't have (unset, or CUSTOM) is not a run
                // these two can share. The START is consumed so it is not applied later.
                if (diff > 5) {
                    TO1_LOG("[coop] START difficulty %u is not a standard difficulty - not applied\n", diff);
                }
                else if (guest) {
                    // Latch the seed before any game call, and block the guest's own save
                    // before run init (that write can happen on this same frame). The client
                    // does not open a page here: mpmenu::Tick opens character select.
                    // An old session may have ended on this START frame.
                    // Finish teardown first so it cannot suppress the new cue.
                    if (multiplayer && !net::session::IsRunning() && g_hooksOn)
                        StopSession();
                    coop::lobby::FreshStart();
                    ArmNoReturnSetup(seed, diff, true);
                    g_boardChanges.store(0);
                    if (g_boardStatHook && g_hkRogueSetCategorySeed) g_boardRules.store(boardRules);
                    TO1_LOG("[board] START %u brings the host's rules %05X\n", startId, g_boardRules.load());
                    TO1_LOG("[save] saving goes off now: this will be the host's run\n");
                    coop::mpmenu::OnGuestStart(startId, seed, diff);
                }
                else {
                    // The host already opened character select from the difficulty button.
                    // Taking our own START must not push another page.
                    ArmNoReturnSetup(seed, diff, false);
                }
            }
            if (coop::lobby::TakeLeaveSessionCue() && net::session::IsRunning()) {
                TO1_LOG("[coop] joining a friend's lobby - leaving our own session first\n");
                StopSession();
            }
            // our host left its run but not the lobby (QUIT TO MAIN MENU lands on MULTIPLAYER: link phase InLobby). Its
            // session stays up and streams nothing, so the enemies we follow / park kept their AI off for the rest of the round
            // (enemysync TickFollowers drops a follower after 3 s without ReleaseTakeOver, TickUnclaimedEnemies parks every new spawn).
            // Leave the session as when the host leaves the lobby (enemies::Reset gives them their AI back), once
            // we fight, and do not reconnect while our run goes on alone. A failed / finished run's results and Hideout keep the session.
            const auto hostPhase = static_cast<coop::setupflow::Phase>(static_cast<uint8_t>(coop::link::PartnerPhase()));
            const bool aloneInRun = coop::setupflow::GuestAloneInRun(coop::lobby::IsLobbyHost(), coop::link::GetState() == coop::link::State::Up,
                hostPhase, FramePlayerExists() && InNoReturn());
            static uint64_t s_aloneSince = 0;          // 4 s first: the client's HOLDOUT puts its own spawn targets back after
            const uint64_t aloneMs = GetTickCount64();   // 3 s without host counters; enemies::Reset would drop them unrestored
            if (!aloneInRun) s_aloneSince = 0;
            else if (!s_aloneSince) s_aloneSince = aloneMs;
            if (aloneInRun && aloneMs - s_aloneSince >= 4000 && net::session::IsRunning() && !InNoReturnHub()) {
                constexpr StringId64 kEmMgr = 0x497AF998F2826F83ull, kEmEncounter = 0x7CE3A5D28BE64F9Aull;   // as enemysync TickEncEnd
                static_assert(kEmMgr == SID("ss-encounter-manager-1") && kEmEncounter == SID("encounter"), "SIDs");
                if (ENTITY::DOES_EXIST(kEmMgr) && static_cast<StringId64>(DC::Call<"get-script-state">(kEmMgr)) == kEmEncounter) {
                    TO1_LOG("[coop] the host left its run (link phase %u) while we fight - leaving the session, our run goes on alone\n", static_cast<unsigned>(hostPhase));
                    Flash("Your partner left the run - you play on alone");
                    StopSession();
                }
            }
            if (multiplayer && !net::session::IsRunning() && g_hooksOn)
                coop::lobby::SuppressReconnect(); // stop cleanup runs later in this same tick
            static net::session::lifecycle::Rejoin s_rejoin;
            if (net::session::TakeTimedOut()) s_rejoin.OnTimeout();
            else if (net::session::IsConnected()) s_rejoin = {};
            // PeerReady: cut off while the host still loaded, the last phase we heard is ReadyToLoad, and Take asks only once
            if (s_rejoin.Take(!multiplayer, coop::link::GetState() == coop::link::State::Up, coop::setupflow::PeerReady(hostPhase))) {
                TO1_LOG("[coop] the session timed out but the host is still in the run (try %d) - joining it again\n", s_rejoin.tries);
                coop::lobby::FreshStart();
            }
            if (!aloneInRun)
                // only from the run START gave us, never from Story or our own run (invite accepted there)
                if (const uint64_t host = coop::lobby::TakeConnectCue(g_clock, FramePlayerExists() && InNoReturn() && RunIsCoop())) JoinSteamHost(host);

            // In the No Return world with a live player, the lobby host publishes psy_session=1
            // so the guest's connect cue fires. One attempt per visit: StartSession returns
            // early when there is no player, and calling it every frame would spam the HUD.
            const bool nrLive = FramePlayerExists() && CurrentWorld() == SID("world-rogue");
            // PrepareSession can run on the menu, before world-rogue exists. Refresh
            // once the chosen No Return character is actually in the world.
            // Refresh on first entry and when the game resolves a different look later.
            if (!net::session::IsRunning()) s_nrLookLatched = false;
            static uint64_t lastLook = 0, pollAt = 0;
            if (nrLive && net::session::IsRunning() &&
                (!s_nrLookLatched || (g_cfg.look == "auto" && GetTickCount64() >= pollAt))) {
                pollAt = GetTickCount64() + 1000;
                const auto look = DC::Call<"rogue-get-player-character-look">();
                if (!s_nrLookLatched || (look && look != ~0ull && look != lastLook)) {
                    lastLook = look;
                    s_nrLookLatched = true;
                    EnsureLocalIdentity();
                }
            }
            // Back on a front-end page with no player: the run is over. A Hideout
            // to encounter load also drops the player for a few seconds, but no
            // menu page is on top then, so the session and the seed stay.
            if (s_wasNrLive && !FramePlayerExists()) {
                const uint64_t top = MENU2::GET_TOP_PAGE_IN_STACK(MenuStack::main);
                const bool menu = top == SID("canvas.menuRoot.main.menu/page-rogue")
                    || top == SID("canvas.menuRoot.main.menu/page-game-select")
                    || top == SID("menu/page-rogue") || top == SID("menu/page-game-select");
                if (menu) {
                    TO1_LOG("[coop] back on the menu - the session ends\n");
                    if (net::session::IsRunning()) StopSession();
                    ClearNoReturnLaunch();
                    s_wasNrLive = false;
                    s_nrLookLatched = false;
                }
            }
            if (nrLive) s_wasNrLive = true;
            if (!(coop::lobby::IsLobbyHost() && nrLive)) g_nrHostKick = false;
            else if (!net::session::IsRunning() && !g_nrHostKick) {
                g_nrHostKick = true;
                TO1_LOG("[coop] we are in the run - starting the session\n");
                StartSession();
            }

            if (!g_nrDiffApplied && g_coopNrDiff != 0xFF && nrLive) {
                g_nrDiffApplied = true;
                const uint64_t mine = DC::Call<"get-difficulty">();
                if (mine != g_coopNrDiff) {
                    DC::Call<"set-difficulty">(static_cast<uint64_t>(g_coopNrDiff));
                    TO1_LOG("[coop] No Return difficulty %llu -> START's %u\n",
                        static_cast<unsigned long long>(mine), g_coopNrDiff);
                }
            }
        }

        void StopSession()
        {
            coop::lobby::SuppressReconnect();
            if (net::session::IsRunning()) {
                TO1_LOG("[coop] leaving the session\n");
                net::session::Leave();
            }
            multiplayer = false;
            ResetBarrierSession();
            coop::enemies::Reset();
            coop::world::Reset();
            coop::callouts::Reset();
            coop::audio::Reset();
            g_partnerLookWait = false;
            coop::nrlook::ResetPartnerLook();
            g_hostNode = 0;
            g_hostFriendlyFire = false;
            if (g_guestOwnDifficulty >= 0) {                // put our own difficulty back
                if (ENTITY::DOES_EXIST(SID("player"))) DC::Call<"set-difficulty">(static_cast<uint64_t>(g_guestOwnDifficulty));
                TO1_LOG("[coop] difficulty restored to our own %d\n", g_guestOwnDifficulty);
                g_guestOwnDifficulty = -1;
            }
            net::hooks::RemoveMultiplayerHooks(); // disable callbacks while retaining worker trampolines
        }

        bool GameFocused()
        {
            HWND fg = GetForegroundWindow();
            if (!fg) return false;
            DWORD pid = 0;
            GetWindowThreadProcessId(fg, &pid);
            return pid == GetCurrentProcessId();
        }

        bool Pressed(int vk)
        {
            static bool down[256] = {};
            const bool now = (GetAsyncKeyState(vk) & 0x8000) != 0;
            const bool edge = now && !down[vk & 0xFF];
            down[vk & 0xFF] = now;
            return edge;
        }

        // One-line on-screen message under the status line, shown for a few seconds.
        char  g_flash[160] = {};
        float g_flashUntil = 0.0f;
        bool  g_flashAnywhere = false;   // also outside our mode: saving is off, or this run is not the partner's
        void Flash(const char* msg, bool anywhere)
        {
            g_flashAnywhere = anywhere;
            snprintf(g_flash, sizeof(g_flash), "%s", msg);
            g_flashUntil = g_clock + 5.0f;
        }

        // ---------------------------------------------------------------- No Return diagnostics
        // Logging only.
        bool ExeIs160();
        bool SigAt(uint32_t rva, const uint8_t* sig, size_t n);

        // ---------------------------------------------------------------- Hideout buddy sublevel
        // t2r-lev-buddy-scar-jacket is the level that carries c-lev-1 (art lev-gameplay). Stream
        // it for a MULTIPLAYER Hideout. Leave it resident across encounters.
        constexpr const char* kNrHideoutBuddyLevel = "t2r-lev-buddy-scar-jacket";
        constexpr uint64_t kNrBuddyWaitTimeoutMs = 5000;
        constexpr uint64_t kNrBuddyPollEveryMs = 250;

        enum class BuddyLoadState : uint8_t { Idle, Loading, Ready, TimedOut };
        BuddyLoadState g_nrBuddyState = BuddyLoadState::Idle;
        uint64_t g_nrBuddyRequestedAtMs = 0;
        uint64_t g_nrBuddyNextPollMs = 0;

        // ENTITY::GET_SPAWNER is DC::Call<"get-spawner">. That script walks every spawner of the
        // loaded levels and returns 0 when the name is absent. Invoke returns -1 only when the script symbol
        // itself is missing; that is not a spawner.
        bool HasHideoutBuddySpawner()
        {
            const uintptr_t sp = reinterpret_cast<uintptr_t>(ENTITY::GET_SPAWNER("c-lev-1"));
            return sp != 0 && sp != static_cast<uintptr_t>(-1);
        }

        void RequestHideoutBuddyLevel(uint64_t nowMs, const char* reason)
        {
            if (g_nrBuddyState != BuddyLoadState::Idle) return;
            if (HasHideoutBuddySpawner()) {
                g_nrBuddyState = BuddyLoadState::Ready;
                return;
            }
            MEMORY::LOAD_LEVEL(kNrHideoutBuddyLevel);
            g_nrBuddyState = BuddyLoadState::Loading;
            g_nrBuddyRequestedAtMs = nowMs;
            g_nrBuddyNextPollMs = nowMs + kNrBuddyPollEveryMs;
            TO1_LOG("[partner] loading the body for the partner's copy (%s)\n", reason ? reason : "");
        }

        void TickHideoutBuddyLevel()
        {
            const uint64_t nowMs = GetTickCount64();
            if (!InNoReturn()) {
                g_nrBuddyState = BuddyLoadState::Idle;
                g_nrBuddyRequestedAtMs = 0;
                g_nrBuddyNextPollMs = 0;
                return;
            }
            // Hideout AND encounters. The partner copy is always c-lev-1 in No Return.
            const bool want = FramePlayerExists() && RunIsCoop()
                && (coop::lobby::InLobby() || net::session::IsRunning());
            if (want && (g_nrBuddyState == BuddyLoadState::Ready || g_nrBuddyState == BuddyLoadState::TimedOut) && nowMs >= g_nrBuddyNextPollMs) {
                g_nrBuddyNextPollMs = nowMs + 1000;          // get-spawner walks every spawner: 1 Hz
                if (!HasHideoutBuddySpawner()) {
                    TO1_LOG("[partner] the body for the partner's copy is not here - loading it again\n");
                    g_nrBuddyState = BuddyLoadState::Idle;
                }
            }
            if (want && g_nrBuddyState == BuddyLoadState::Idle)
                RequestHideoutBuddyLevel(nowMs, InNoReturnHub() ? "MULTIPLAYER Hideout" : "MULTIPLAYER encounter");

            if (g_nrBuddyState == BuddyLoadState::Loading && nowMs >= g_nrBuddyNextPollMs) {
                g_nrBuddyNextPollMs = nowMs + kNrBuddyPollEveryMs;
                if (HasHideoutBuddySpawner()) {
                    g_nrBuddyState = BuddyLoadState::Ready;
                    TO1_LOG("[partner] the body for the partner's copy is loaded (%llu ms)\n", static_cast<unsigned long long>(nowMs - g_nrBuddyRequestedAtMs));
                }
                else if (nowMs - g_nrBuddyRequestedAtMs >= kNrBuddyWaitTimeoutMs) {
                    g_nrBuddyState = BuddyLoadState::TimedOut;
                    g_nrBuddyNextPollMs = nowMs + 30000;   // then asked for again
                    TO1_LOG("[partner] WARNING: the body for the partner's copy did not load in %llu ms\n", static_cast<unsigned long long>(nowMs - g_nrBuddyRequestedAtMs));
                }
            }
        }

        // ---------------------------------------------------------------- No Return discovery (NR1)
        // The game world of the current task ([[task]+0x120]+0x18): "world-rogue" in No Return.
        StringId64 ReadWorld()
        {
            const uintptr_t t = static_cast<uintptr_t>(DC::Call<"task-get-current">());
            if (!PlausiblePtr(t)) return 0;
            const uintptr_t node = ReadPtr(t + 0x120);
            uint64_t w = 0;
            return (node && SafeRead(node + 0x18, &w, 8)) ? w : 0;
        }

        // Where the game is, in the log whenever it changes (campaign chapter part / task, No
        // Return hideout / encounter): one line per change, plus the task object's names when
        // the part (node) changes. Cheap (one script call a second), runs solo too -- it is
        // how the No Return modes get mapped.
        void LogWhereWeAre()
        {
            static float next = 0.0f;
            static TaskId last{};
            if (g_clock < next) return;
            next = g_clock + 1.0f;
            if (!ENTITY::DOES_EXIST(SID("player"))) return;
            TaskId cur;
            if (!CurrentTask(cur)) return;
            const bool noReturn = CurrentWorld() == SID("world-rogue");
            if (cur.node == last.node && cur.task == last.task && cur.day == last.day) return;
            last = cur;
            TO1_LOG("[where] we are in %016llX / %016llX, difficulty %llu%s\n", static_cast<unsigned long long>(cur.node), static_cast<unsigned long long>(cur.task),
                static_cast<unsigned long long>(DC::Call<"get-difficulty">()), noReturn ? ", No Return" : "");
        }

        // Name tags: the partner's name centred 2.1 m above its puppet. world-space-to-screen-space
        // is 1280x720 across the full view. DrawTextPrintV X is the wider virtual width
        // (VoteTextScale), Y is not. Hidden behind the camera (camera +Z is forward) and beyond 80 m.
        float VoteTextScale();
        const char* DownedLine(bool self);                 // below

        // the partner's health uses the game's own No Return companion health widget first: ss-hud2-buddy-status
        // (lambda FF6D060A4EE49FC6) shows "hud-buddy-status/buddy-health-attachable" (gui2-widgets.pak: health icon + red
        // "progress" bar) on a buddy's 'headb through gui2-show-attachable-widget/f, then gui2-set-progress-bar-percent on its
        // "progress" child, every frame. That native is typed (descriptor q1 is data: no DC::Call), so its body is called:
        // exe+1E90DC0(&id, parent 38523836EA50677A, asset, owner process, joint, &offset, 6, 0.25f, curve C199D6F887D9901B).
        // 0 instead of that last id. It names a spring (exe+20554E0) that lets the icon trail the joint in the world: 0.53 m behind a
        // partner running 4 m/s, half a second to settle after a crouch. The game only shows it on a buddy held in a grab, who stands still.
        // id = the widget's path id, 0 = refused ("HUD is not currently spawned" / parent missing). The same owner + joint +
        // asset finds the same widget again (exe+1E54850), the touch stamp (+0x4C0) keeps it up, it fades when not re-shown.
        uint64_t ShowGameWidgetRaw(uint64_t parent, const char* asset, uintptr_t owner, uint64_t joint, float up, int style, float smooth)
        {
            using Fn = uint64_t* (__fastcall*)(uint64_t*, uint64_t, const char*, uintptr_t, uint64_t, const float*, int, float, uint64_t);
            alignas(16) const float offset[4] = { 0.0f, up, 0.0f, 0.0f };   // in the world, over the joint
            uint64_t id = 0;
            __try {
                reinterpret_cast<Fn>(g_base + 0x1E90DC0)(&id, parent, asset, owner, joint, offset, style, smooth, 0);
            }
            __except (EXCEPTION_EXECUTE_HANDLER) { id = 0; }
            return id;
        }

        bool GameWidgetsOk()
        {
            static int s_ok = -1;
            if (s_ok < 0) {
                static const uint8_t kSig[] = { 0x48, 0x89, 0x5C, 0x24, 0x10, 0x55, 0x56, 0x57, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xEC, 0x60 };
                s_ok = (ExeIs160() && SigAt(0x1E90DC0, kSig, sizeof kSig) && coop::gui2::Ready()) ? 1 : 0;
                to1log::Hook("the partner's health bar in the game's style", s_ok);
            }
            return s_ok != 0;
        }

        // True when the game's widget shows `frac` over this copy this frame (else the caller draws its own bar).
        bool ShowGameHealthWidget(StringId64 npc, float frac, uint64_t tint = SID("t2-red"))   // the bar's own colour
        {
            static int s_noBar = 0;
            static float s_retryAt = 0.0f;
            if (s_noBar > 60 || !GameWidgetsOk() || g_clock < s_retryAt) return false;
            const uintptr_t owner = static_cast<uintptr_t>(DcManager::LookupObject(npc));
            const uint64_t id = owner ? ShowGameWidgetRaw(0x38523836EA50677Aull, "hud-buddy-status/buddy-health-attachable", owner, SID("headb"), 0.2f, 6, 0.25f) : 0;   // engine npc bar: +0.2 m
            if (!id) {
                s_retryAt = g_clock + 5.0f;      // HUD not up: drawn bar meanwhile, no error print every frame
                return false;
            }
            uint64_t bar = id;                   // gui2-build-widget-path(id, "progress") = FNV-1a of "." + "progress" continued from id
            for (const char* c = ".progress"; *c; ++c) bar = 0x100000001B3ull * (bar ^ static_cast<uint8_t>(*c));
            if (!coop::gui2::Widget(bar)) {      // children may come a frame late; ~1 s without one = wrong path guess
                if (++s_noBar > 60) {
                    TO1_LOG("[hp] game health widget %016llX has no progress child -> drawn bar from now on\n", static_cast<unsigned long long>(id));
                }
                return false;
            }
            s_noBar = 0;
            DC::Call<"gui2-assign-to-category">(id, 256ull);                    // as the game's script does
            DC::Call<"gui2-set-progress-bar-percent">(bar, frac, 0.0f, 12ull);
            DC::Call<"gui2-set-widget-palette-tint">(bar, tint);
            return true;
        }

        // a melee move with the partner as its DEFENDER (PlayerNetState.inMelee 2 or 3) for 1 s = grabbed / bitten / choked.
        bool GrabHeld(int i, bool defender)
        {
            static float s_since[kMaxNetPlayers] = {};
            return i >= 0 && i < kMaxNetPlayers && coop::presence::GrabHeldStep(s_since[i], defender, g_clock);
        }

        // the partner off screen, behind the camera or past the 80 m tag range -> "< Name 34m" at the screen
        // edge toward them (presence-logic.hpp), red while grabbed / under 25 % / dead / down. Down: at any distance, also with partner_pointer=0.
        void DrawPartnerPointer(const Vector3& head, const Vector3& camPos, float fx, float fy, float fz, float dist, bool onScreen,
            const char* name, int hp, bool grabbed, const char* down)
        {
            if (!coop::InNoReturn() || (!down && (!g_cfg.partnerPointer || (dist < 5.0f && !grabbed) || TIME::IS_GAME_PAUSED()))) return;
            const float lift = coop::presence::ForwardLift((head.x - camPos.x) * fx + (head.y - camPos.y) * fy + (head.z - camPos.z) * fz, dist);
            const Vector2 s = SYSTEM::WORLD_TO_SCREEN(Vector3(head.x + lift * fx, head.y + lift * fy, head.z + lift * fz));
            if (!std::isfinite(s.x) || !std::isfinite(s.y)) return;
            const coop::presence::EdgePin pin = coop::presence::PinToEdge(s.x, s.y, onScreen);
            const char arrow[3] = { pin.arrow, pin.arrow ? ' ' : '\0', 0 };
            char text[96];
            snprintf(text, sizeof text, "%s%s%s%s %dm%s", arrow, name, down ? " " : "", down ? down : "",
                dist < 9999.0f ? static_cast<int>(dist + 0.5f) : 9999, down ? "" : grabbed ? " GRABBED!" : hp == 0 ? " DEAD" : "");
            const float vs = VoteTextScale();
            const vec2 sz = DebugDrawCommon::GetTextWidthHeight(text, 0.55f);
            const float x = (std::min)((std::max)(pin.x * vs - sz.x * 0.5f, 8.0f), 1280.0f * vs - sz.x - 8.0f);
            const float y = (std::min)((std::max)(pin.y - sz.y * 0.5f, 8.0f), 720.0f - sz.y - 8.0f);
            const bool alarm = down || grabbed || (hp >= 0 && hp < 64);
            DebugDrawCommon::DrawTextPrintV(x, y, 0.55f, alarm ? _rgb(255, 80, 80) : _rgb(255, 255, 255), "%s", text);
        }

        // hp: -1 no health line, 0 dead, 1..255 = PlayerNetState.healthPct. down: the partner is down, this line instead of his health
        void DrawNameTagFor(StringId64 npc, const char* name, const Vector3& camPos, float fx, float fy, float fz, float above = 2.1f, int hp = -1,
            bool grabbed = false, const char* down = nullptr)
        {
            if (!npc || !ENTITY::DOES_EXIST(npc)) return;
            Vector3 head = LOCATOR::GET_TRANSFORM(npc).Position;
            head.y += above;
            const float dx = head.x - camPos.x, dy = head.y - camPos.y, dz = head.z - camPos.z;
            const float dist = std::sqrt(dx * dx + dy * dy + dz * dz);
            const Vector2 s = SYSTEM::WORLD_TO_SCREEN(head);
            const bool onScreen = dx * fx + dy * fy + dz * fz > 0.0f && std::isfinite(s.x) && std::isfinite(s.y)
                && s.x >= 0.0f && s.x <= 1280.0f && s.y >= 0.0f && s.y <= 720.0f;
            if (dist > 80.0f || !onScreen) {
                if (hp >= 0 || down) DrawPartnerPointer(head, camPos, fx, fy, fz, dist, onScreen, name, hp, grabbed, down);   // partner only
                return;
            }
            const float scale = dist < 15.0f ? 0.7f : 0.55f;
            const vec2 sz = DebugDrawCommon::GetTextWidthHeight(name, scale);
            const float vs = VoteTextScale();
            const float drawX = s.x * vs - sz.x * 0.5f;
            const float drawY = s.y - sz.y;
            DebugDrawCommon::DrawTextPrintV(drawX, drawY, scale, _rgb(255, 255, 255), "%s", name);
            if (hp < 0 && !down) return;
            // health under the tag. Rectangles are 1280 wide (x = s.x), text is VoteTextScale wide (x = s.x * vs).
            const float top = s.y + 2.0f, fsz = scale * 0.75f;
            if (hp == 0 && !down) {
                const vec2 d = DebugDrawCommon::GetTextWidthHeight("DEAD", fsz);
                DebugDrawCommon::DrawTextPrintV(s.x * vs - d.x * 0.5f, top, fsz, _rgb(255, 80, 80), "%s", "DEAD");
                return;
            }
            const float hold = down ? downed::PartnerRevive() : 0.0f;   // down: the bar is his time left, or our hold in white
            const float frac = hold > 0.0f ? hold : down ? downed::PartnerShare() : hp / 255.0f;
            char pct[24];   // "REVIVING 100% (60s)"
            if (down || grabbed) snprintf(pct, sizeof pct, "%s", down ? down : downed::SelfState() == downed::State::Up && coop::enemies::PullTarget() ? "GRABBED! PULL IT OFF" : "GRABBED!");
            else snprintf(pct, sizeof pct, "%d%%", (std::max)(1, (hp * 100 + 127) / 255));
            const uint32_t pctColor = (down || grabbed || hp < 64) ? _rgb(255, 80, 80) : _rgb(235, 235, 235);   // red under 25 %
            const vec2 t = DebugDrawCommon::GetTextWidthHeight(pct, fsz);
            if (ShowGameHealthWidget(npc, frac, hold > 0.0f ? SID("t2-white") : SID("t2-red"))) {   // the game's bar sits over the head; the number stays under the tag
                DebugDrawCommon::DrawTextPrintV(s.x * vs - t.x * 0.5f, top, fsz, pctColor, "%s", pct);
                return;
            }
            const float w = dist < 15.0f ? 56.0f : 40.0f, h = dist < 15.0f ? 6.0f : 4.0f, x1 = s.x - w * 0.5f;
            DebugDrawCommon::DrawRectangle(x1 - 1.0f, top - 1.0f, x1 + w + 1.0f, top + h + 1.0f, _rgba(8, 8, 8, 190));
            DebugDrawCommon::DrawRectangle(x1, top, x1 + w * frac, top + h,
                hold > 0.0f ? _rgb(240, 240, 240) : down ? _rgb(255, 80, 80)
                : frac > 0.5f ? _rgb(120, 235, 120) : frac > 0.25f ? _rgb(255, 200, 60) : _rgb(255, 80, 80));
            DebugDrawCommon::DrawTextPrintV((x1 + w + 4.0f) * vs, top + h * 0.5f - t.y * 0.5f, fsz, _rgb(235, 235, 235), "%s", pct);
        }

        // the partner's health byte for its tag; -1 (no line) while its state is stale (link stall / not yet in)
        int PartnerHealthByte(const NetPlayer& p)
        {
            if (!p.hasState || p.SecondsSinceLastPacket(net::session::Now()) > 3.0f) return -1;
            return p.State().health > 0.0f ? (std::max)(1, static_cast<int>(p.State().healthPct)) : 0;   // their own report decides "dead"
        }

        constexpr float kTagAboveLying = 1.0f;   // a prone body's head is ~0.3 m up: 2.1 m left the tag floating 1.8 m over it
        constexpr float kTagAboveKneel = 1.55f;  // a crouching body: head ~1.1 m
        void DrawNameTags()
        {
            const char* down = DownedLine(false);          // a downed partner shows also with nametags=0
            if ((!g_cfg.nametags && !down) || !FramePlayerExists()) return;   // cached per coop tick
            const bool connected = net::session::IsConnected();
            const uintptr_t camLoc = CAMERA::GET_CAMERA_LOCATOR();
            if (!camLoc) return;
            const Vector3 camPos = LOCATOR::GET_LOCATOR_POSITION(camLoc);
            const Quaternion cq = LOCATOR::GET_LOCATOR_ROTATION(camLoc);
            // rotate (0,0,1) by the camera quaternion
            const float fx = 2.0f * (cq.x * cq.z + cq.w * cq.y);
            const float fy = 2.0f * (cq.y * cq.z - cq.w * cq.x);
            const float fz = 1.0f - 2.0f * (cq.x * cq.x + cq.y * cq.y);

            if (connected)
                for (NetPlayer& p : NetPlayers::Remotes()) {
                    if (!p.spawned) continue;
                    const downed::State his = downed::PartnerState();
                    const float want = p.State().isProne || his != downed::State::Up ? kTagAboveLying : p.State().isCrouched ? kTagAboveKneel : 2.1f;
                    static float s_above[kMaxNetPlayers]{};
                    float& above = s_above[p.netSlot];       // down with the body in ~0.4 s; it jumped 0.55-1.1 m in one frame
                    above = above > 0.0f ? above + (want - above) * (std::min)(1.0f, 8.0f * TIME::GET_DELTA_TIME()) : want;
                    const int hp = his == downed::State::Down && !down ? -1 : PartnerHealthByte(p);   // the 1 % he is held at says nothing
                    DrawNameTagFor(p.npcSid, p.name[0] ? p.name : "Partner", camPos, fx, fy, fz, above, hp,
                        GrabHeld(p.netSlot, hp > 0 && p.State().inMelee >= 2) || (hp > 0 && p.State().inMelee == 3), down);   // 3: at once, he can be helped
                }
            if (!g_cfg.nametags || !InNoReturn() || !RunIsCoop()) return;   // nothing of ours in the Story or the game's own No Return

            // our own name over our own character too (user request), solo or not, next to the vote tag.
            // Solo never ran EnsureLocalIdentity, so take the Steam / ini name once here (not its look probe).
            static bool s_named = false;
            if (!s_named && !connected) {
                s_named = true;
                const bool useSteamName = (g_cfg.name == "Player") && net::steam::Available();
                net::session::SetLocalName(useSteamName ? net::steam::MyName() : g_cfg.name.c_str());
            }
            const bool selfLying = DC::Call<"player-is-prone?">() == 1 || downed::SelfState() != downed::State::Up;
            DrawNameTagFor(SID("player"), net::session::LocalName(), camPos, fx, fy, fz,
                selfLying ? kTagAboveLying : 1.95f);   // ~half a foot lower (user)
        }

        // Watch map changes every frame. Keep the prior task through loading screens
        // and preserve encounter counters when only the script task changes.
        // The first sighting of the world is not a change.
        void TrackNoReturnTask()
        {
            static bool seen = false;
            static StringId64 node = 0, task = 0;
            if (!FramePlayerExists()) return; // retain identity across loads; cached per coop tick
            if (CurrentWorld() != SID("world-rogue")) {
                seen = false;
                return;
            }
            TaskId cur;
            if (!CurrentTask(cur)) return;
            if (!seen) {
                seen = true;
                node = cur.node;
                task = cur.task;
                return;
            }
            if (cur.node == node && cur.task == task) return;
            const bool changedMap = node != cur.node;
            node = cur.node;
            task = cur.task;
            // The barrier clears enemy streams at epoch changes. A task change
            // inside a running encounter must preserve cumulative damage totals.
            if (!coop::enemies::EncounterEpoch() || node == SID("t2r-hub-proto"))
                coop::enemies::Reset();
            if (changedMap || !coop::enemies::EncounterEpoch()) coop::world::Reset();
        }

        // ---------------------------------------------------------------- Hideout encounter vote (B1)
        // Game 1.6.0, timestamp 0x687DF976.
        // SsManager::BroadcastEvent(Process*, filter, Event&) is exe+0x1B8B1D0's callee at
        // exe+0x1B8ADA0. The event pointer is the third argument. [event+0] is the SID,
        // [event+0x28] / [event+0x38] are the first two boxed 16-byte args, [event+0x128]
        // is the arg count. Holding the launch is "do not call the original".
        // Releasing calls SsManager's 6-arg broadcast at exe+0x1B8B1D0:
        //   rcx = exe+0x934C9C0, rdx = encounter SID, r8/r9 = arg0/arg1,
        //   [rsp+0x20] / [rsp+0x28] = two zeroed boxed values.
        // That call enters this hook again; the thread-local bypass lets it through.
        // Run depth is exe+0x1049410(rcx ignored, rdx = depth SID). The card table is
        // RogueManager exe+0x4162CD0: count at +0x1528, records of 0x80 at +0x528.
        constexpr uint32_t kRvaBroadcastEvent = 0x1B8ADA0;
        constexpr uint32_t kRvaBroadcast = 0x1B8B1D0;
        constexpr uint32_t kRvaDepth = 0x1049410;
        constexpr uint32_t kRvaCardCount = 0x41641F8;   // manager + 0x1528
        constexpr uint32_t kRvaCards = 0x41631F8;       // manager + 0x528
        constexpr uint64_t kEncounterSid = 0xA9456E5567D0CE70ull;
        constexpr uint64_t kDepthSid = 0xA3CFA1D0C8AA075Aull;
        constexpr uint32_t kCardStride = 0x80;
        constexpr uintptr_t kBroadcastMgr = 0x934C9C0;
        static_assert(kRvaRogue + 0x528 == kRvaCards, "card table is RogueManager+0x528");
        static_assert(kRvaRogue + 0x1528 == kRvaCardCount, "card count is RogueManager+0x1528");

        const uint8_t kBroadcastEventSig[] = {
            0x48, 0x89, 0x5C, 0x24, 0x08, 0x48, 0x89, 0x6C, 0x24, 0x20, 0x56, 0x57, 0x41, 0x54,
            0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xEC, 0x70
        };
        const uint8_t kBroadcastSig[] = {
            0x48, 0x89, 0x5C, 0x24, 0x08, 0x48, 0x89, 0x6C, 0x24, 0x10, 0x56, 0x57, 0x41, 0x54,
            0x41, 0x56, 0x41, 0x57, 0x48, 0x81, 0xEC, 0x80, 0x01, 0x00, 0x00
        };
        const uint8_t kDepthSig[] = { 0x40, 0x53, 0x48, 0x83, 0xEC, 0x30 };

        SafetyHookInline g_hkBroadcast;
        bool g_voteOk = false;
        bool g_depthOk = false;
        thread_local bool g_voteBypass = false;
        coop::encvote::Machine g_vote;
        bool g_voteWasHub = false;
        coop::encvote::HideoutWaitWatch g_hideoutWait;
        coop::encvote::StartedWatch g_started;
        coop::encvote::BoxWarn g_boxWarn;
        uint8_t g_voteArg0[16] = {};
        uint8_t g_voteArg1[16] = {};
        bool g_voteHaveArg1 = false;
        uint64_t g_voteClickSender = 0;     // [event+0x08] / [event+0x10] of the held click, for the release log
        uint32_t g_voteClickSenderId = 0;
        // the board photo with menu focus (ss-map-table-photo broadcasts AD014E9614238D9F(index, ...) on focus)
        constexpr uint64_t kPhotoFocusSid = 0xAD014E9614238D9Full;
        uint8_t g_voteFocusArg0[16] = {};
        int32_t g_voteFocusCard = -1;

        bool Rpm(uintptr_t addr, void* out, size_t n)
        {
            if (!addr || !out || !n) return false;
            SIZE_T got = 0;
            return ReadProcessMemory(GetCurrentProcess(), reinterpret_cast<const void*>(addr), out, n, &got)
                && got == n;
        }

        bool ExeIs160()
        {
            const auto* base = reinterpret_cast<const uint8_t*>(g_base ? g_base : reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr)));
            if (!base) return false;
            const auto* dos = reinterpret_cast<const IMAGE_DOS_HEADER*>(base);
            if (dos->e_magic != IMAGE_DOS_SIGNATURE || dos->e_lfanew <= 0 || dos->e_lfanew > 0x1000) return false;
            const auto* nt = reinterpret_cast<const IMAGE_NT_HEADERS64*>(base + dos->e_lfanew);
            return nt->Signature == IMAGE_NT_SIGNATURE && nt->FileHeader.TimeDateStamp == 0x687DF976;
        }

        bool SigAt(uint32_t rva, const uint8_t* sig, size_t n)
        {
            const uintptr_t addr = g_base + rva;
            return Readable(addr, n) && memcmp(reinterpret_cast<const void*>(addr), sig, n) == 0;
        }

        uint64_t MixByte(uint64_t h, uint64_t v, int n)
        {
            for (int i = 0; i < n; ++i) {
                h ^= (v >> (8 * i)) & 0xFFull;
                h *= 1099511628211ull;
            }
            return h;
        }

        // FNV-1a over the in-range card records. 0 means the table could not be read.
        // A real hash is forced off zero so "unknown" stays distinct from a board.
        uint64_t BoardKey()
        {
            uint32_t n = 0;
            if (!Rpm(g_base + kRvaCardCount, &n, 4) || !n || n >= 0x21) return 0;
            uint8_t buf[0x20 * kCardStride];
            if (n && !Rpm(g_base + kRvaCards, buf, static_cast<size_t>(n) * kCardStride)) return 0;
            uint64_t h = 14695981039346656037ull;
            h = MixByte(h, n, 4);
            for (uint32_t i = 0; i < n; ++i) {
                const uint8_t* e = buf + static_cast<size_t>(i) * kCardStride;
                uint64_t id = 0, node = 0, sub = 0;
                uint32_t mode = 0;
                std::memcpy(&id, e + 0x00, 8);
                std::memcpy(&mode, e + 0x08, 4);
                std::memcpy(&node, e + 0x10, 8);
                std::memcpy(&sub, e + 0x18, 8);
                h = MixByte(h, id, 8);
                h = MixByte(h, mode, 4);
                h = MixByte(h, node, 8);
                h = MixByte(h, sub, 8);
            }
            return h ? h : 1;
        }

        bool CardOf(int32_t index, uint64_t* id, uint64_t* node, uint64_t* sub)
        {
            uint32_t n = 0;
            if (index < 0 || !Rpm(g_base + kRvaCardCount, &n, 4) || n >= 0x21) return false;
            if (static_cast<uint32_t>(index) >= n) return false;
            uint8_t e[kCardStride];
            if (!Rpm(g_base + kRvaCards + static_cast<uintptr_t>(index) * kCardStride, e, sizeof(e))) return false;
            std::memcpy(id, e + 0x00, 8);
            std::memcpy(node, e + 0x10, 8);
            std::memcpy(sub, e + 0x18, 8);
            return true;
        }

        bool CardRec(int32_t index, uint8_t out[kCardStride])
        {
            uint32_t n = 0;
            if (index < 0 || !Rpm(g_base + kRvaCardCount, &n, 4) || n >= 0x21 || static_cast<uint32_t>(index) >= n) return false;
            return Rpm(g_base + kRvaCards + static_cast<uintptr_t>(index) * kCardStride, out, kCardStride);
        }

        // "HUNTED - Capitol Hill - with Lev", "MYSTERY", or "Card #N" when the record can't be read.
        void CardLabel(int32_t index, char* out, size_t n, bool peerVote = false)
        {
            uint8_t e[kCardStride];
            if (!CardRec(index, e)) { snprintf(out, n, "Card #%d", index + 1); return; }
            uint64_t id = 0, buddy = 0;
            int32_t mode = -1;
            std::memcpy(&id, e + 0x00, 8);
            std::memcpy(&mode, e + 0x08, 4);
            std::memcpy(&buddy, e + 0x20, 8);
            coop::encvote::FormatCardLabel(out, n, index, id, mode, buddy, coop::encvote::ConcealCard(e), peerVote);
        }

        // Avoid dumping unrevealed encounters. Vote diagnostics use the same label as the overlay.
        bool BoxCard(const uint8_t raw[16], int32_t* card)
        {
            uint32_t type = 0;
            std::memcpy(&type, raw + 12, 4);
            const uint16_t t = static_cast<uint16_t>(type);
            if (t != 2 && t != 3 && t != 4 && t != 5) return false;   // i32 u32 i64 u64
            int64_t wide = 0;
            std::memcpy(&wide, raw, 8);
            if (wide < 0 || wide >= 0x21) return false;
            *card = static_cast<int32_t>(wide);
            return true;
        }

        int32_t ReadDepth()
        {
            if (!g_depthOk) return -1;
            using Fn = int32_t(__fastcall*)(void*, uint64_t);
            const int32_t d = reinterpret_cast<Fn>(g_base + kRvaDepth)(nullptr, kDepthSid);
            return d;
        }

        // The same test ss-hub-manager makes to place us beside the box (ss-hub-lockbox: paid out = the first is 1)
        bool HoldForRewardBox(uint64_t now, int32_t depth)
        {
            using Fn = int32_t(__fastcall*)(void*, uint64_t);
            const auto stat = [](uint64_t sid) { return reinterpret_cast<Fn>(g_base + kRvaDepth)(nullptr, sid); };
            const int r = g_boxWarn.Hold(now, depth, g_depthOk && depth > 0 && stat(0x70D19A647E81A4BCull) == 0 && stat(0x30D60DDECA440939ull) == 1);
            if (r == 1) {
                TO1_LOG("[vote] our reward box is still closed: this pick is held\n");
                Flash("Your reward box is still closed - open it first, or close the board and pick again to leave it");
            }
            return r != 0;
        }

        // RUN DIGEST. Both PCs send what their runs must agree on every 2 s (net session, main
        // thread) and log each field that differs, once per value pair; the own digest is logged on change (solo check). Heals,
        // both PCs in the Hideout of the same run: (1) PRNG category 0B49458E128C35A4 -- seeded once per run, never per encounter,
        // drawn by ss-modifier-tripwire-map (which spawner group gets the tripwires) and rogue-encounter-funcs -- is caught up by
        // extra draws on the PC that is behind, so the next card's tripwires sit on the same spawners on both PCs; (2) the client
        // takes the host's difficulty (as the START does once).
        constexpr uint64_t kTrapCat = 0x0B49458E128C35A4ull;
        constexpr uint64_t kIndexSid = 0x47CB08FCD5FE82DBull;   // svar encounter-index
        CoopRunDigest g_rdRx{}, g_rdMineLogged{};
        uint64_t g_rdRxMs = 0, g_rdRoute = 0;
        uint16_t g_rdSeq = 0;
        bool     g_rdRxAny = false;
        uint32_t g_otherRun = 0;                           // guest: our run has this seed, the host's another one
        uint64_t g_rdPair[8] = {};
        uint64_t g_rdPend[8] = {};                         // a difference seen once, waiting for the partner's next digests
        uint16_t g_rdPendSeq[8] = {};
        int      g_rdLogs = 0;

        bool ReadRunDigest(CoopRunDigest& d)
        {
            uint8_t rm[0x90] = {};
            if (!Rpm(g_base + kRvaRogue, rm, sizeof rm)) return false;
            uint8_t custom = 0;
            d.flags = static_cast<uint8_t>((rm[0x80] ? 1 : 0) | (InNoReturnHub() ? 2 : 0)
                | (Rpm(g_base + 0x416EA08, &custom, 1) && custom ? 4 : 0));
            d.difficulty = static_cast<uint8_t>(DC::Call<"get-difficulty">());
            d.depth = static_cast<int16_t>(ReadDepth());
            using Fn = int32_t(__fastcall*)(void*, uint64_t);
            d.index = static_cast<int16_t>(g_depthOk ? reinterpret_cast<Fn>(g_base + kRvaDepth)(nullptr, kIndexSid) : -1);
            if (!Rpm(g_base + kRvaRogue + 0x72CC, &d.primarySeed, 4)) return false;
            uint32_t n = 0;
            if (!Rpm(g_base + kRvaCardCount, &n, 4) || n >= 0x21) return false;
            uint8_t buf[0x20 * kCardStride];
            if (n && !Rpm(g_base + kRvaCards, buf, static_cast<size_t>(n) * kCardStride)) return false;
            uint64_t h = MixByte(14695981039346656037ull, n, 4);
            for (uint32_t i = 0; i < n; ++i) {
                const uint8_t* e = buf + static_cast<size_t>(i) * kCardStride;
                uint64_t companion = 0;
                std::memcpy(&companion, e + 0x20, 8);
                if (static_cast<int>(i) == d.index && companion) d.flags |= 8;
                for (int o = 0x00; o < 0x20; ++o) h = MixByte(h, e[o], 1);   // id, mode, task, subtask
                for (int o = 0x30; o < 0x44; ++o) h = MixByte(h, e[o], 1);   // seeds, faction, layout
                uint32_t sk = 0;
                std::memcpy(&sk, e + 0x78, 4);
                sk = (std::min)(sk, 6u);
                h = MixByte(h, sk, 4);
                for (uint32_t k = 0; k < sk; ++k) { uint64_t v = 0; std::memcpy(&v, e + 0x48 + 8 * k, 8); h = MixByte(h, v, 8); }
            }
            d.board = h ? h : 1;
            uint32_t seed = 0, draws = 0;
            if (PrngCategory(kTrapCat, seed, draws)) { d.trapSeed = seed; d.trapDraws = static_cast<uint16_t>((std::min)(draws, 0xFFFFu)); }
            return true;
        }

        void TickRunDigest()
        {
            static uint64_t s_nextMs = 0;
            const uint64_t now = GetTickCount64();
            if (now < s_nextMs) return;
            s_nextMs = now + 2000;
            // the partner's seq starts at 1 again after its game restarts; our stored one made OnRunDigest drop every digest
            // of the new session (int16 window) for as long as the first one ran
            if (!net::session::IsConnected()) g_rdRxAny = false;
            if (!coop::InNoReturn()) return;
            CoopRunDigest d{};
            if (!ReadRunDigest(d)) return;
            CoopRunDigest cmp = d;
            if (std::memcmp(&cmp, &g_rdMineLogged, sizeof d) != 0) {
                g_rdMineLogged = d;
                TO1_LOG("[run-check] ours: %s%s, difficulty %u, depth %d, card %d, seed %08X, board %016llX, trap draws %08X/%u\n",
                    (d.flags & 1) ? "running" : "no run", (d.flags & 2) ? ", in the Hideout" : "", d.difficulty, d.depth, d.index, d.primarySeed,
                    static_cast<unsigned long long>(d.board), d.trapSeed, d.trapDraws);
            }
            if (!net::session::IsConnected()) return;
            d.seq = ++g_rdSeq;
            net::session::SendEvent(NEVT_COOP_RUNDIGEST, d);
            if (!g_rdRxAny || g_rdRoute != net::session::ConnectionGeneration() || now - g_rdRxMs > 5000) return;   // no fresh partner digest
            const CoopRunDigest& p = g_rdRx;
            const bool host = net::session::IsHost();
            const auto check = [&](int f, const char* name, uint64_t mine, uint64_t theirs) {
                const uint64_t pair = (mine * 1099511628211ull) ^ theirs ^ (mine == theirs ? 0 : 1ull << 63);   // a plain 1 gave 0 (= nothing pending) for ours 0, theirs 1
                // a difference is a MISMATCH only when the partner's third digest after it (2 s apart) still shows it. Depth
                // (encounter success), index (card release) and the end of a run come 0.3-3 s apart on the two PCs
                if (mine == theirs) g_rdPend[f] = 0;
                else if (pair != g_rdPend[f] || static_cast<uint16_t>(p.seq - g_rdPendSeq[f]) < 3) {
                    if (pair != g_rdPend[f]) { g_rdPend[f] = pair; g_rdPendSeq[f] = p.seq; }
                    return;
                }
                if (pair == g_rdPair[f]) return;
                g_rdPair[f] = pair;
                if (mine != theirs && ++g_rdLogs <= 400)
                    TO1_LOG("[run-check] DIFFERENT %s: %s %llX, %s %llX (depth %d/%d, %s)\n", name, host ? "host" : "client",
                        static_cast<unsigned long long>(mine), host ? "client" : "host", static_cast<unsigned long long>(theirs),
                        d.depth, p.depth, (d.flags & 2) ? "Hideout" : "encounter");
            };
            check(0, "run going on", d.flags & 1, p.flags & 1);
            check(1, "seed", d.primarySeed, p.primarySeed);
            // two different runs never fit: every enemy here that the host doesn't have stayed frozen and unseen
            if (!host && (d.flags & p.flags & 1) && d.primarySeed != p.primarySeed && g_rdPend[1] && static_cast<uint16_t>(p.seq - g_rdPendSeq[1]) >= 3) {
                g_otherRun = d.primarySeed;
                TO1_LOG("[coop] the host is in another run (seed %08X, ours %08X) - leaving the session\n", p.primarySeed, d.primarySeed);
                Flash("Your partner is in another run - quit to the menu to play on together", true);
                StopSession();
                return;
            }
            check(2, "board (cards / skulls)", d.board, p.board);
            check(3, "encounters won", static_cast<uint16_t>(d.depth), static_cast<uint16_t>(p.depth));
            check(4, "card", static_cast<uint16_t>(d.index), static_cast<uint16_t>(p.index));
            check(5, "difficulty", d.difficulty, p.difficulty);
            // the RNG fields only where both runs stand still (Hideout): in encounters the PCs draw at different moments
            // (waves up to 20 s apart), every draw logged a MISMATCH and the shared line cap was gone before a real one came
            const bool bothHub = (d.flags & 2) && (p.flags & 2);
            if (bothHub) check(6, "trap draws", (static_cast<uint64_t>(d.trapSeed) << 16) | d.trapDraws, (static_cast<uint64_t>(p.trapSeed) << 16) | p.trapDraws);
            if (!(d.flags & 2) || !(p.flags & 2) || d.primarySeed != p.primarySeed || d.depth != p.depth) return;   // heals: same run, both in the Hideout
            const int extra = coop::TrapRngCatchUp(d.trapSeed, d.trapDraws, p.trapSeed, p.trapDraws);
            for (int i = 0; i < extra; ++i) DC::Call<"rogue-get-next-random-number-for-category">(kTrapCat, 0ull);
            if (extra) TO1_LOG("[run-check] trap draws were behind the partner's (%u of %u): caught up by %d\n", d.trapDraws, p.trapDraws, extra);
            if (!host && p.difficulty != d.difficulty && p.difficulty <= kMaxDifficulty) {
                if (g_guestOwnDifficulty < 0) g_guestOwnDifficulty = d.difficulty;   // put back by StopSession, as OnWhere does
                DC::Call<"set-difficulty">(static_cast<uint64_t>(p.difficulty));
                if (++g_rdLogs <= 400) TO1_LOG("[run-check] difficulty %u -> the host's %u\n", d.difficulty, p.difficulty);
            }
        }

        // ONE ENCOUNTER RESULT FOR BOTH (score-logic.hpp). Our counters go to the partner; the moment our score script starts to
        // score, the shared numbers are written into it, so its own points, bonuses and rank follow from them.
        constexpr uint64_t kScoreMgr = SID("ss-score-manager-1"), kDefenseMgr = SID("ss-defense-manager-1"), kFullHealth = 0x0C5B80327836A593ull;
        std::mutex g_scoreMx;                              // the script may run on another thread than our tick
        coop::score::Shared g_score;

        bool ReadScore(coop::score::Values& v)
        {
            if (!ENTITY::DOES_EXIST(kScoreMgr)) return false;   // get-int32 reports a script error for a missing process
            v.seconds = floatFromUint64(DC::Call<"get-float">(coop::score::kSeconds, kScoreMgr));
            for (int i = 0; i < coop::score::kCount; ++i) {
                const auto& c = coop::score::kCounters[i];
                if (c.is == coop::score::Is::Health) {
                    if (ENTITY::DOES_EXIST(kDefenseMgr)) v.n[i] = static_cast<int32_t>(DC::Call<"get-int32">(kFullHealth, kDefenseMgr) - DC::Call<"get-int32">(c.sid, kDefenseMgr));
                    continue;
                }
                v.n[i] = c.is == coop::score::Is::Flag ? DC::Call<"get-boolean">(c.sid, kScoreMgr) == 1
                    : static_cast<int32_t>(c.is == coop::score::Is::List ? DC::Call<"darray-count">(c.sid) : DC::Call<"get-int32">(c.sid, kScoreMgr));
            }
            const int stunned = static_cast<int32_t>(DC::Call<"darray-count">(coop::score::kStunnedList));
            for (int i = 0; i < stunned && v.stunned < coop::score::kMaxStunned; ++i)
                if (const uintptr_t box = DC::Call<"darray-at">(coop::score::kStunnedList, static_cast<uint64_t>(i)); San(box))
                    v.who[v.stunned++] = coop::score::Short(Rd<uint64_t>(box));
            return true;
        }

        void WriteScore(const coop::score::Values& v, const coop::score::Values& ours)
        {
            using coop::score::At;
            DC::Call<"set-float">(coop::score::kSeconds, v.seconds, kScoreMgr);
            for (int i = 0; i < coop::score::kCount; ++i) {
                const auto& c = coop::score::kCounters[i];
                int64_t n = v.n[i];
                if (i == At("molotovs")) n += ours.n[At("molotov-hits")] - v.n[At("molotov-hits")];   // the script takes the length of our own list off it
                if (c.is == coop::score::Is::Flag) DC::Call<"set-boolean">(c.sid, static_cast<uint64_t>(n != 0), kScoreMgr);
                else if (c.is == coop::score::Is::Health) {
                    if (n != ours.n[i] && ENTITY::DOES_EXIST(kDefenseMgr)) DC::Call<"set-int32">(c.sid, DC::Call<"get-int32">(kFullHealth, kDefenseMgr) - static_cast<uint64_t>(n), kDefenseMgr);
                }
                else if (c.is == coop::score::Is::Int) DC::Call<"set-int32">(c.sid, static_cast<uint64_t>(n), kScoreMgr);
            }
        }

        void SendScore(uint32_t epoch, bool isResult, const coop::score::Values& v)
        {
            static std::atomic<uint16_t> s_seq{ 0 };
            CoopScoreEvent e{ epoch, ++s_seq, isResult, v.stunned, v.seconds, {}, {} };
            static_assert(sizeof e.n == sizeof v.n && sizeof e.who == sizeof v.who);
            std::memcpy(e.n, v.n, sizeof e.n);
            std::memcpy(e.who, v.who, sizeof e.who);
            net::session::SendEvent(NEVT_COOP_SCORE, e);
        }

        void TickScore()
        {
            static uint64_t s_lookMs = 0, s_sentMs = 0, s_resultMs = 0;
            static coop::score::Values s_sent;
            const uint32_t epoch = coop::enemies::EncounterEpoch();
            const uint64_t now = GetTickCount64();
            coop::score::Shared s;
            {
                std::lock_guard lock(g_scoreMx);
                if (epoch != g_score.epoch) { s_sentMs = s_resultMs = 0; s_sent = {}; }
                g_score.Enter(epoch);
                s = g_score;
            }
            if (!epoch || !net::session::IsConnected()) return;
            if (s.scored) {                                // the script holds the shared numbers now
                if (!s.mine || now - s_resultMs < 2000) return;   // again every 2 s: he may be joining again
                s_resultMs = now;
                SendScore(epoch, true, s.result);
                return;
            }
            if (now - s_lookMs < 250) return;
            s_lookMs = now;
            coop::score::Values v;
            if (!ReadScore(v) || (v.SameCounts(s_sent) && now - s_sentMs < 2000)) return;   // again every 2 s: the partner may have entered later
            s_sent = v;
            s_sentMs = now;
            SendScore(epoch, false, v);
        }

        // The score script logs each line of its result through 'log-event: "Encounter Index: .." right before it reads the
        // first counter, then every row, the total and the rank.
        SafetyHookInline g_hkLogEvent;
        uint64_t* __fastcall hk_LogEvent(uint64_t* out, int argc, const uint64_t* args, void* ctx)
        {
            boot::AwaitHook<g_hkLogEvent>();
            char name[32], text[200];
            if (argc >= 3 && args && CopyJointName(reinterpret_cast<const char*>(args[0]), name, sizeof name)
                && !std::strncmp(name, "rogue-score-display", 19) && CopyJointName(reinterpret_cast<const char*>(args[2]), text, sizeof text)) {
                coop::score::Values ours, use;
                if (!std::strncmp(text, "Encounter Index:", 16) && ReadScore(ours)) {
                    coop::score::Shared was;
                    bool shared = false, tell = false;
                    {
                        std::lock_guard lock(g_scoreMx);
                        was = g_score;
                        shared = g_score.Score(ours, tell);
                        use = g_score.result;
                    }
                    if (shared) WriteScore(use, ours);
                    if (!was.scored) TO1_LOG("[score] encounter %u: %s\n", was.epoch, !shared ? "no numbers from the partner, only ours count" : tell ? "one result for both" : "one result for both, the partner scored first");
                    for (int i = 0; shared && !was.scored && i < coop::score::kCount; ++i)
                        if (use.n[i]) TO1_LOG("[score]   %s: ours %d, the partner's %d -> %d\n", coop::score::kCounters[i].name, ours.n[i], was.theirs.n[i], use.n[i]);
                }
                TO1_LOG("[score] %s\n", text);
            }
            return g_hkLogEvent.unsafe_fastcall<uint64_t*>(out, argc, args, ctx);
        }

        void InstallScoreHook()
        {
            // push rbx/rbp/rsi/rdi/r12/r14/r15; sub rsp,0E0h (no RIP-relative bytes)
            static const uint8_t kLogEvent[16] = { 0x40, 0x53, 0x55, 0x56, 0x57, 0x41, 0x54, 0x41, 0x56, 0x41, 0x57, 0x48, 0x81, 0xEC, 0xE0, 0x00 };
            HookIfMatches(g_hkLogEvent, 0x1A4AF50, kLogEvent, reinterpret_cast<void*>(hk_LogEvent), "encounter result");
            boot::ready<g_hkLogEvent>.store(true, std::memory_order_release);
        }

        // the partner is loading into or playing this run. A partner back in the lobby (rejoined or quit mid-run)
        // never votes, never reaches the barrier and does not fight here: treat it as no partner.
        bool PartnerInRun()
        {
            return RunIsCoop() && coop::setupflow::PeerReady(static_cast<coop::setupflow::Phase>(static_cast<uint8_t>(coop::link::PartnerPhase())));   // not from our own run while in a friend's lobby
        }

        bool VoteLinked()
        {
            if (g_vote.failOpen) return false;
            if (!InNoReturnHub()) return false;
            if (!coop::lobby::PartnerId() || coop::lobby::MemberCount() < 2) return false;
            if (!PartnerInRun()) return false;             // a lobby-only partner held our card click forever
            return coop::link::GetState() == coop::link::State::Up;
        }

        const char* VotePartner()
        {
            const char* who = coop::link::PartnerName();
            return (who && who[0]) ? who : "your friend";
        }

        void LogBoard(uint64_t mine, uint64_t peer)
        {
            static bool s_same = false;                    // a line when it changes, not for every board
            if (!mine || !peer || (mine == peer && s_same)) return;
            s_same = mine == peer;
            TO1_LOG("[board] ours %016llX, the partner's %016llX: %s\n",
                static_cast<unsigned long long>(mine), static_cast<unsigned long long>(peer), mine == peer ? "same" : "DIFFERENT");
        }

        // BroadcastEvent defers a broadcast made outside the engine's delivery phase (which is
        // where this tick runs): it flags event+0x12A bit 1, queues a copy, and the frame loop
        // hands the copy back to BroadcastEvent later, after the bypass below has ended. The
        // token, armed first, lets that one copy through (hk_BroadcastEvent).
        void FireRelease(uint64_t nowMs)
        {
            alignas(16) uint8_t missing[16] = {};
            alignas(16) uint8_t zero5[16] = {};
            alignas(16) uint8_t zero6[16] = {};
            g_vote.ArmOwnRelease(nowMs, g_voteArg0);
            using Fn = void(__fastcall*)(void*, uint64_t, const void*, const void*, const void*, const void*);
            struct Bypass { Bypass() { g_voteBypass = true; } ~Bypass() { g_voteBypass = false; } } bypass;
            reinterpret_cast<Fn>(g_base + kRvaBroadcast)(
                reinterpret_cast<void*>(g_base + kBroadcastMgr), kEncounterSid,
                g_voteArg0, g_voteHaveArg1 ? g_voteArg1 : missing, zero5, zero6);
            (void)bypass;
        }

        uint8_t VoteBits(int32_t card)
        {
            uint8_t e[kCardStride];
            uint64_t buddy = 0;
            if (CardRec(card, e)) std::memcpy(&buddy, e + 0x20, 8);
            return buddy ? coop::encvote::kVoteUp | coop::encvote::kVoteCompanion : coop::encvote::kVoteUp;
        }

        // True = swallow this delivery. False = the caller runs the original.
        bool TakeEncounter(uintptr_t event)
        {
            uint8_t ev[0x130];
            if (!Rpm(event, ev, sizeof(ev))) return false;
            uint16_t argc = 0;
            std::memcpy(&argc, ev + 0x128, 2);
            if (argc < 1 || argc > 16) return false;
            int32_t card = -1;
            if (!BoxCard(ev + 0x28, &card) && (argc < 2 || !BoxCard(ev + 0x38, &card))) {
                TO1_LOG("[vote] this encounter click has no card number (%u values) - not held\n", argc);
                return false;
            }
            uint64_t id = 0, node = 0, sub = 0;
            if (!CardOf(card, &id, &node, &sub)) {
                TO1_LOG("[vote] card %d is not on the board - not held\n", card);
                return false;
            }
            const int32_t depth = ReadDepth();
            const uint64_t now = GetTickCount64();
            if (HoldForRewardBox(now, depth)) return true;
            if (!g_vote.OnLocalVote(now, ev + 0x28, card, depth, node, sub, coop::setupflow::SettleMs(coop::link::PingMs()))) {
                return true;
            }
            std::memcpy(g_voteArg0, ev + 0x28, 16);
            std::memcpy(&g_voteClickSender, ev + 0x08, 8);
            std::memcpy(&g_voteClickSenderId, ev + 0x10, 4);
            g_voteHaveArg1 = argc >= 2;
            if (g_voteHaveArg1) std::memcpy(g_voteArg1, ev + 0x38, 16);
            coop::link::SendEncVote(VoteBits(card), card, depth, node, sub);
            char label[96];
            CardLabel(card, label, sizeof(label));
            TO1_LOG("[vote] we picked card %d \"%s\" (depth %d)\n", card, label, depth);
            return true;
        }

        int __fastcall hk_BroadcastEvent(void* mgr, void* filter, void* event)
        {
            boot::AwaitHook<g_hkBroadcast>();
            const uintptr_t ev = reinterpret_cast<uintptr_t>(event);
            if (g_voteBypass) {
                g_hkBroadcast.unsafe_fastcall<void>(mgr, filter, event);
                // Our release, delivered on the spot (deferred bit clear): no copy is coming, so
                // the token must not stay armed. The SID check keeps an unrelated nested
                // broadcast from clearing it.
                uint64_t sid = 0;
                uint8_t flags = 0;
                if (ev && Rpm(ev, &sid, 8) && sid == kEncounterSid && Rpm(ev + 0x12A, &flags, 1) && !(flags & 2))
                    g_vote.ClearOwnRelease();
                return 0;
            }
            uint64_t sid = 0;
            if (!g_voteOk || !event || !Rpm(ev, &sid, 8) || sid != kEncounterSid) {
                int32_t focus = -1;   // same boxed index as the click's arg0
                uint8_t tmp[16]{};
                if (sid == kPhotoFocusSid && Rpm(ev + 0x28, tmp, sizeof(tmp)) && BoxCard(tmp, &focus)) {
                    memcpy(g_voteFocusArg0, tmp, sizeof(tmp));
                    g_voteFocusCard = focus;
                }
                uint64_t who = 0;                          // a replayed hit on the Rat King: his script takes no share of it (RatKingReplay)
                if (sid == 0x17635CC65F7FDD2Eull && coop::enemies::RatKingReplayNow() && Rpm(ev + 0x38, &who, 8) && who == 0x4338A33FA90A7E57ull) return 0;
                g_hkBroadcast.unsafe_fastcall<void>(mgr, filter, event);
                return 0;
            }
            uint8_t arg0[16] = {};
            if (Rpm(ev + 0x28, arg0, 16) && g_vote.TakeOwnRelease(GetTickCount64(), arg0)) {
                g_hkBroadcast.unsafe_fastcall<void>(mgr, filter, event);
                return 0;
            }
            if (!VoteLinked() || !TakeEncounter(ev)) {
                g_hkBroadcast.unsafe_fastcall<void>(mgr, filter, event);
                return 0;
            }
            return 0;
        }

        // custom-run--is-chained-infected-blacklisted?, asked by ss-chained-infected-manager only. It places no chained infected where
        // a companion comes along, but the companion on a card is per player: the PC without one had them alone, and the partner's
        // game knew nothing of them. Either player's companion counts for both.
        constexpr uint32_t kRvaNoChained = 0x104E8C0;
        SafetyHookInline g_hkNoChained;

        uint64_t* __fastcall hk_NoChained(uint64_t* out, int argc, const uint64_t* args)
        {
            g_hkNoChained.unsafe_fastcall<uint64_t*>(out, argc, args);
            if (g_vote.partnerCompanion && PartnerInRun()) {
                *out = 1;
                static uint32_t s_told = ~0u;              // asked again and again: 27,000 lines in one session
                if (const uint32_t epoch = enemies::EncounterEpoch(); epoch != s_told) {
                    s_told = epoch;
                    TO1_LOG("[enemies] no chained infected here: the partner brings a companion\n");
                }
            }
            return out;
        }

        void InstallEncounterVote()
        {
            if (!g_base) g_base = reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr));
            if (!ExeIs160()) {
                to1log::Hook("encounter vote (game is not 1.6.0)", false);
                return;
            }
            const bool eventOk = SigAt(kRvaBroadcastEvent, kBroadcastEventSig, sizeof(kBroadcastEventSig));
            const bool castOk = SigAt(kRvaBroadcast, kBroadcastSig, sizeof(kBroadcastSig));
            g_depthOk = SigAt(kRvaDepth, kDepthSig, sizeof(kDepthSig));
            if (!eventOk || !castOk) {
                to1log::Hook("encounter vote", false);
                return;
            }
            boot::Install<g_hkBroadcast>(reinterpret_cast<void*>(g_base + kRvaBroadcastEvent),
                reinterpret_cast<void*>(hk_BroadcastEvent));
            g_voteOk = static_cast<bool>(g_hkBroadcast);
            to1log::Hook("encounter vote", g_voteOk);
            static const uint8_t kNoChained[16] = { 0x83, 0x3D, 0xA9, 0x44, 0x11, 0x03, 0x01, 0x75, 0x14, 0x83, 0x3D, 0xE4, 0xFB, 0x11, 0x03, 0x00 };
            HookIfMatches(g_hkNoChained, kRvaNoChained, kNoChained, reinterpret_cast<void*>(hk_NoChained), "chained infected rule");
        }

        void TickEncounterVote()
        {
            if (!g_voteOk) return;
            const uint64_t now = GetTickCount64();
            const bool hub = InNoReturnHub();
            if (g_voteWasHub && !hub) {
                const bool was = g_vote.OnHideoutLeave();
                g_vote.OnPeerVote(now, false, -1, -1, 0, 0);
                // Clear the cached outgoing ballot even if the real partner left before launch.
                if (was) coop::link::SendEncVote(0, -1, -1, 0, 0);
                g_vote.SetBoardKeys(0, coop::link::PeerBoardKey(), now);
                coop::link::SendBoardKey(0);
                g_boxWarn = {};                            // a new run reaches the same depth again
                TO1_LOG("[vote] left the Hideout\n");
            }
            g_voteWasHub = hub;
            {   // why the partner's vote is not coming yet (DrawVoteBanner shows it)
                const bool linked = hub && RunIsCoop() && coop::lobby::PartnerId() && coop::lobby::MemberCount() >= 2
                    && coop::link::GetState() == coop::link::State::Up;
                uint8_t runOn = 1;                         // 0 = the run is over (its results are up): nothing to wait for, the partner may be leaving already
                Rpm(g_base + kRvaRogue + 0x80, &runOn, 1);
                if (g_hideoutWait.Update(now, linked, PartnerInRun(), runOn && !g_vote.peer.active ? coop::link::PeerBoardKey() : 1))
                    TO1_LOG("[vote] %s\n", g_hideoutWait.shown == coop::encvote::HideoutWait::OnTheWay ? "partner not at the board yet - line shown" : g_hideoutWait.shown == coop::encvote::HideoutWait::LeftRun ? "partner left the run (back in the menu) - line shown" : "line cleared");
            }
            if (!hub) return;
            if (g_vote.local.active && !coop::lobby::PartnerId() && g_vote.OnHideoutLeave()) coop::link::SendEncVote(0, -1, -1, 0, 0);   // he left for good: our pick is not held for the next one

            const uint64_t peer = coop::link::PeerBoardKey();
            const uint64_t mine = BoardKey();
            // 0 is a failed read, not an empty board. A real board hashes to non-zero.
            if (mine && mine != g_vote.myBoardKey) {
                coop::link::SendBoardKey(mine);
                LogBoard(mine, peer);
                g_vote.SetBoardKeys(mine, peer, now);
            } else if (peer != g_vote.peerBoardKey) {
                if (g_vote.myBoardKey || peer) LogBoard(g_vote.myBoardKey, peer);
                g_vote.SetBoardKeys(g_vote.myBoardKey, peer, now);
            }

            uint8_t active = 0;
            int32_t card = -1, depth = -1;
            uint64_t node = 0, sub = 0;
            const CoopRunDigest &his = g_rdRx, &ours = g_rdMineLogged;
            const bool fresh = g_rdRxAny && net::session::IsConnected() && g_rdRoute == net::session::ConnectionGeneration()
                && now - g_rdRxMs <= 5000 && his.primarySeed == ours.primarySeed;
            const bool started = g_started.Update(now, fresh, ours.flags, his.flags, ours.depth, his.depth, ours.index, his.index);
            const bool linked = VoteLinked();
            if (linked && coop::link::PeerEncVote(&active, &card, &depth, &node, &sub) && active)
                g_vote.OnPeerVote(now, true, card, depth, node, sub, (active & coop::encvote::kVoteCompanion) != 0);
            else if (linked && started) {
                if (!g_vote.peer.active) TO1_LOG("[vote] the partner is already in card %d, his pick got lost - taken from the run check\n", his.index);
                g_vote.OnPeerVote(now, true, his.index, his.depth, 0, 0, (his.flags & 8) != 0);
            }
            else if (g_vote.peer.active)
                g_vote.OnPeerVote(now, false, -1, -1, 0, 0);

            if (g_vote.PollWatchdog(now))
                TO1_LOG("[vote] still in the Hideout after try %d\n", g_vote.retryCount);
            {
                static bool s_open = false;
                if (g_vote.failOpen && !s_open)
                    TO1_LOG("[vote] WARNING: the encounter did not start after %d tries - the game decides alone now\n", g_vote.retryCount);
                s_open = g_vote.failOpen;
            }
            if (!g_vote.ShouldRelease(now)) return;
            TO1_LOG("[vote] both agree: starting card %d (try %d)\n", g_vote.local.card, g_vote.retryCount + 1);
            g_vote.NoteRelease(now);      // in flight before the call: a direct delivery may launch at once
            FireRelease(now);
        }

        // ---------------------------------------------------------------- board card marks
        // The same physical photo remains visible while the HUD zooms or pans.
        constexpr int kMaxPhotos = 0x20;
        uint64_t g_boardPage = 0;

        uint64_t BoardPage()
        {
            const uint64_t top = MENU2::GET_TOP_PAGE_IN_STACK(MenuStack::hudMenuStack);
            if (!top || top == ~0ull) return 0;
            char name[96] = {};
            coop::gui2::Name(coop::gui2::Widget(top), name, sizeof(name));
            return std::strstr(name, "t2r-map-table") ? top : 0;
        }

        // the partner's card votes when selected here, also where it is burned on our board. Marlene's trait (DC
        // 79B16C1800A44556: character 10 and svar A93B936B29F804FA < 1) makes one off-path card per run pickable (photo state 4)
        // on her PC only; the game sends no 'player-next-task for a burned photo, so client could not vote the host's
        // card 3. The encounter manager launches whatever index the event carries (no reachability check).
        void TickFollowPeerPick()
        {
            static bool s_pad = false, s_mouse = false;
            static coop::encvote::FollowPress press;
            if (!g_voteOk || !InNoReturnHub()) { press = {}; return; }
            const uint64_t now = GetTickCount64();
            const bool pad = DC::JOYPAD_COMMAND_ACTIVE(SID("menu-select"));
            const bool mouse = GameFocused() && (GetAsyncKeyState(VK_LBUTTON) & 0x8000) != 0;
            const bool edge = (pad && !s_pad) || (mouse && !s_mouse);
            s_pad = pad;
            s_mouse = mouse;
            // a click focuses its photo a frame later (ss-map-table-photo C58 -> CB0 focus event); the 50 ms wait lets the game's own
            // click on a card that is selectable here land first (it carries Marlene's trait flag, ours does not)
            if (!g_boardPage || !VoteLinked()) { press = {}; return; }
            if (!press.Poll(g_vote, now, g_boardPage, g_voteFocusCard, edge)) return;
            // The cached page refreshes at 100 ms, later than this 50 ms fallback.
            if (!coop::gui2::Ready() || BoardPage() != g_boardPage) return;
            const int32_t card = g_voteFocusCard;
            uint64_t id = 0, node = 0, sub = 0;
            if (!CardOf(card, &id, &node, &sub)) return;
            const int32_t depth = ReadDepth();
            if (HoldForRewardBox(now, depth)) return;
            if (!g_vote.OnLocalVote(now, g_voteFocusArg0, card, depth, node, sub, coop::setupflow::SettleMs(coop::link::PingMs()))) return;
            std::memcpy(g_voteArg0, g_voteFocusArg0, 16);
            g_voteHaveArg1 = false;               // the 1-arg click form: our character spends no trait
            g_voteClickSender = 0;
            g_voteClickSenderId = 0;
            coop::link::SendEncVote(VoteBits(card), card, depth, node, sub);
            char label[96];
            CardLabel(card, label, sizeof(label));
            TO1_LOG("[vote] the partner's card %d \"%s\" (depth %d) is selected here too\n", card, label, depth);
        }

        void TickBoardMarks()
        {
            TickFollowPeerPick();                 // every frame (press edges)
            static uint64_t s_nextMs = 0;
            const uint64_t now = GetTickCount64();
            if (!g_voteOk || now < s_nextMs || !coop::gui2::Ready()) return;
            s_nextMs = now + 100;
            const uint64_t page = InNoReturnHub() ? BoardPage() : 0;
            // the closed-page probe is gone: every log since says the page and photo widgets are freed ~1 s after close.
            if (page == g_boardPage) return;
            if (g_boardPage || !page) g_voteFocusCard = -1;
            g_boardPage = page;
        }

        // Encounter load barrier. The clock scale is the game's own
        // set-clock-multiplier/f (TIME::SET_CLOCK_MULTIPLIER). Scale 0 stops
        // the simulation delta. The frame loop, the overlay, and this tick
        // (channel 2 uses GetTickCount64) keep running.
        coop::barrier::Machine g_barrier;
        bool g_barrierFrozen = false;

        // shared pause. The partner's pause state (NEVT_COOP_PAUSE); while it holds, our clock is held with the barrier's
        // own freeze, so its enemies, timers and attacks on its copy stand still with it (before: the paused player's copy kept
        // being attacked here and the hits reached it in its pause menu; a paused client's delegated enemies lost their lease).
        struct PartnerPause { bool any = false, reported = false, menu = false; uint16_t seq = 0; uint64_t rxMs = 0, sinceMs = 0; };
        PartnerPause g_pp;
        LocalPause g_localPause;
        bool g_ourCard = false;                            // a first-time tutorial card holds our player on a black screen
        bool RunOver();                                    // below
        uint64_t g_pauseRoute = 0;
        bool PartnerPauseFreeze()
        {
            return g_pp.reported && g_pauseRoute == net::session::ConnectionGeneration() && net::session::IsConnected()
                && InNoReturn() && FramePlayerExists()
                && coop::PartnerPauseHolds(true, GetTickCount64(), g_pp.rxMs, g_pp.sinceMs, g_pp.menu);
        }

        void ApplyBarrierClock()
        {
            const bool want = HoldSharedClock(g_barrier.freezeActive, g_localPause.menu, PartnerPauseFreeze(), g_ourCard);
            if (want == g_barrierFrozen) {
                // set-clock-multiplier/f exe+423F00 keys its request by (clock, native SID, no owner): the slow-time card's
                // per-frame call overwrites our 0 (exe+15534F0) and its request then expires to scale 1 -> re-assert while we hold
                if (want) TIME::SET_CLOCK_MULTIPLIER(0.f);
                return;
            }
            g_barrierFrozen = want;
            TIME::SET_CLOCK_MULTIPLIER(g_barrierFrozen ? 0.f : 1.f);
            TO1_LOG("[start-line] our clock %s\n", !g_barrierFrozen ? "runs" : g_barrier.freezeActive ? "is held: waiting for the partner"
                : g_localPause.menu ? "is held: our menu is open" : "is held: the partner paused");
        }

        bool s_aloneEnc = false;
        void ResetBarrierSession()
        {
            s_aloneEnc = false;
            const bool live = g_barrier.state != coop::barrier::State::Idle || g_barrier.freezeActive || g_barrier.epoch != 0;
            g_barrier.ResetSession();
            g_pp = {};
            g_localPause = {};
            ApplyBarrierClock();
            coop::enemies::SetEncounterEpoch(0);
            if (live) TO1_LOG("[start-line] session over\n");
        }

        void TickEncounterBarrier()
        {
            const uint64_t now = GetTickCount64();
            const uint64_t pid = coop::lobby::PartnerId();
            const bool partner = pid != 0 && coop::lobby::MemberCount() >= 2;
            const bool linkUp = coop::link::GetState() == coop::link::State::Up;
            g_barrier.SetHost(coop::lobby::IsLobbyHost());

            // A new partner, or the partner leaving, must not keep the old epoch.
            // Solo never enters the wait below, so the clock stays at scale 1.
            static uint64_t s_partner = 0;
            if (pid != s_partner) {
                const uint64_t prev = s_partner;
                s_partner = pid;
                if (prev != 0 && (g_barrier.epoch != 0 || g_barrier.state != coop::barrier::State::Idle || g_barrier.freezeActive)) {
                    const bool wasWaiting = g_barrier.state != coop::barrier::State::Idle || g_barrier.freezeActive;
                    g_barrier.ResetSession();
                    coop::enemies::SetEncounterEpoch(0);
                    if (!pid && wasWaiting)
                        TO1_LOG("[start-line] no partner - not waiting\n");
                    else if (!pid)
                        TO1_LOG("[start-line] the partner left - round count reset\n");
                    else
                        TO1_LOG("[start-line] another partner - round count reset\n");
                }
                if (prev != 0 && InNoReturnHub()) coop::enemies::Reset();   // his companion's copy goes with him
            }

            static uint32_t s_encGen = 0;
            const uint32_t gen = coop::link::PeerEncGeneration();
            const bool fresh = gen != s_encGen;
            s_encGen = gen;
            uint32_t peerEpoch = 0;
            uint8_t peerPresent = 0;
            if (coop::link::PeerEncReady(&peerEpoch, &peerPresent))
                g_barrier.Receive(peerEpoch, peerPresent, fresh);
            else
                g_barrier.ClearPeer();

            // No second PC: do not hold the clock. A partner who leaves mid-wait
            // is the same case. A live partner whose link blips stays in the wait.
            TaskId cur{};
            const bool inRunWorld = InNoReturn();
            const bool haveTask = inRunWorld && CurrentTask(cur);
            const bool atHub = haveTask && cur.node == SID("t2r-hub-proto");
            if (!inRunWorld || atHub) coop::enemies::ForgetRound();
            if (!partner || !PartnerInRun()) {
                if (!inRunWorld || haveTask) s_aloneEnc = inRunWorld && !atHub;
                if (g_barrier.OnReturnToHub()) {
                    TO1_LOG("[start-line] no partner - not waiting\n");
                }
            } else if (!inRunWorld || atHub) {
                s_aloneEnc = false;
                if (g_barrier.OnReturnToHub()) {
                    if (linkUp) coop::link::SendEncReady(g_barrier.epoch, 0, true);
                    TO1_LOG("[start-line] encounter over\n");
                }
            } else {
                // A failed task read is not an encounter and not a return. Leave
                // the wait where it is until CurrentTask answers again.
                // a partner that (re)joins the lobby while we fight alone is in its menu / Hideout, not here: entering the
                // wait froze our clock 30 s mid-fight and left our epoch one ahead of its (every later round waited 30 s, enemy sync off).
                // A partner reporting itself in an encounter (a lobby blip of one who never left) still gets the barrier.
                // The lobby was left and joined again in this fight: both PCs count from 0, both stay silent. The guest asks.
                static uint64_t s_ask = 0;
                if (haveTask && s_aloneEnc && !peerPresent && linkUp && !coop::lobby::IsLobbyHost()
                    && g_barrier.state == coop::barrier::State::Idle && now >= s_ask && IsPlacedWithHost()) {
                    s_ask = now + 1000;
                    g_barrier.epoch = 0;                   // a kept number would count past the host's
                    coop::link::SendEncReady(1, coop::barrier::kWaiting);
                }
                if (haveTask && (g_barrier.state != coop::barrier::State::Idle || linkUp) && (!s_aloneEnc || peerPresent))
                    g_barrier.OnEnterEncounter(now);
            }

            const coop::barrier::Step step = g_barrier.Update(now, linkUp && partner && PartnerInRun());
            if (coop::enemies::EncounterEpoch() != g_barrier.ActiveEpoch())
                coop::enemies::SetEncounterEpoch(g_barrier.ActiveEpoch());
            if (step.epochChanged) {
                TO1_LOG("[start-line] encounter %u of this session\n", g_barrier.epoch);
                if (step.epochAdopted) TO1_LOG("[start-line] our round count had drifted - took the partner's %u\n", g_barrier.epoch);
            }
            if (step.sendReliableReady && linkUp)
                coop::link::SendEncReady(g_barrier.epoch, coop::barrier::kReady, true);
            if (step.sendBeacon && !step.sendReliableReady && linkUp)
                coop::link::SendEncReady(g_barrier.epoch, g_barrier.Beacon());
            if (step.warnWait)
                TO1_LOG("[start-line] still waiting for the partner after %llu ms\n",
                    static_cast<unsigned long long>(now - g_barrier.waitingSinceMs));
            if (step.failOpen)
                TO1_LOG("[start-line] WARNING: the partner did not arrive in %llu ms - going on without waiting\n",
                    static_cast<unsigned long long>(now - g_barrier.waitingSinceMs));
            if (step.go && !step.failOpen) TO1_LOG("[start-line] both are in the encounter - GO\n");
        }

        // Sample local intent before applying either hold. The menu can open
        // even while the other PC or encounter barrier already holds our clock.
        void TickSharedPause()
        {
            const uint64_t now = GetTickCount64();
            static uint16_t s_seq = 0;
            static bool s_sent = false, s_sentMenu = false, s_held = false;
            static uint64_t s_lastSend = 0, s_nextFlash = 0, s_route = 0;
            const auto route = net::session::ConnectionGeneration();
            const bool connected = net::session::IsConnected();
            if (!connected || s_route != route) {
                s_route = route;
                s_sent = s_sentMenu = s_held = false;
                s_nextFlash = 0;
                g_localPause = {};
                if (!connected || g_pauseRoute != route) g_pp = {};
            }
            if (!connected) { g_ourCard = false; ApplyBarrierClock(); return; }
            const bool live = InNoReturn() && FramePlayerExists();
            constexpr StringId64 kCards = SID("ss-pause-card-manager-1");
            static uint64_t s_cardUntil = 0;               // 1 s longer: the gap to the next card
            if (live && !InNoReturnHub() && !coop::enemies::EncounterDecided() && !RunOver() && ENTITY::DOES_EXIST(kCards)
                && DC::BoolResult(DC::Call<"get-boolean">(0x52CA28697601F3D5ull, kCards))) s_cardUntil = now + 1000;
            g_ourCard = live && now < s_cardUntil;
            const auto top = live ? MENU2::GET_TOP_PAGE_IN_STACK(MenuStack::ingame) : 0;
            const bool nested = top && top != ~0ull && top != kPauseRootPath && !g_localPause.menu
                && MENU2::IS_PAGE_ON_STACK(MenuStack::ingame, SID("menu/page-sp-in-game"));
            const bool clock = live && TIME::IS_GAME_PAUSED();
            const auto prog = live ? DC::Call<"prog-paused-last-frame?">() : 0;
            const bool paused = g_localPause.Update(now, top, nested, clock, prog && prog != ~0ull, g_barrierFrozen) || g_ourCard;
            const bool menu = g_localPause.menu;
            const bool changed = paused != s_sent || menu != s_sentMenu;
            if (changed || (paused && now - s_lastSend >= 500)) {
                const CoopPauseEvent e{ ++s_seq, uint8_t(paused), uint8_t(menu) };
                net::session::SendEvent(NEVT_COOP_PAUSE, e);
                if (changed) TO1_LOG("[pause] we %s\n", paused ? "paused" : "resumed");
                s_sent = paused;
                s_sentMenu = menu;
                s_lastSend = now;
            }
            ApplyBarrierClock();
            const bool held = PartnerPauseFreeze();
            if (held != s_held) {
                s_held = held;
                TO1_LOG("[pause] partner %s - our clock %s\n", held ? "paused" : (g_pp.reported ? "still paused (no update 2.5 s / held 120 s)" : "resumed"), g_barrierFrozen ? "held" : "released");
                if (!held && g_pp.reported && !g_barrierFrozen) Flash("Your partner is still paused - your game runs again");
            }
            if (held && now >= s_nextFlash) {
                s_nextFlash = now + 4000;
                Flash("Your partner paused the game - waiting for them");
            }
        }

        // virtW / 1280, same scale the lobby glass uses, so the line tracks 16:9 and 21:9.
        // 16:9 stays 1. 3440x1440 is 720 * (3440/1440) / 1280 = 1.34375.
        // the game window is the LARGEST visible client area of this process (the first one found could be a
        // small helper / overlay window, which put the nametags at the wrong X); re-checked every 2 s.
        float VoteTextScale()
        {
            static HWND s_hwnd = nullptr;
            static ULONGLONG s_nextScanMs = 0;
            const ULONGLONG now = GetTickCount64();
            if (!s_hwnd || !IsWindow(s_hwnd) || !IsWindowVisible(s_hwnd) || IsIconic(s_hwnd) || now >= s_nextScanMs) {
                s_nextScanMs = now + 2000;
                struct Find { DWORD pid; HWND hwnd; int64_t area; };
                Find f{ GetCurrentProcessId(), nullptr, 0 };
                EnumWindows([](HWND w, LPARAM lp) -> BOOL {
                    auto* want = reinterpret_cast<Find*>(lp);
                    DWORD pid = 0;
                    GetWindowThreadProcessId(w, &pid);
                    if (pid != want->pid || !IsWindowVisible(w) || IsIconic(w)) return TRUE;
                    RECT rc{};
                    if (!GetClientRect(w, &rc) || rc.right < 64 || rc.bottom < 64) return TRUE;
                    const int64_t area = static_cast<int64_t>(rc.right) * rc.bottom;
                    if (area > want->area) { want->area = area; want->hwnd = w; }
                    return TRUE;
                }, reinterpret_cast<LPARAM>(&f));
                s_hwnd = f.hwnd;
            }
            RECT rc{};
            if (!s_hwnd || IsIconic(s_hwnd) || !GetClientRect(s_hwnd, &rc)) return 1.0f;
            return ClampVoteTextScale(rc.right, rc.bottom);
        }

        constexpr uint32_t kInkHost = _rgb(255, 200, 60);     // gold
        constexpr uint32_t kInkClient = _rgb(100, 190, 255);  // blue
        constexpr uint32_t kInkBoth = _rgb(120, 235, 120);    // green

        bool LocalIsHostForVote() { return coop::lobby::IsLobbyHost(); }

        // The partner's character in our Hideout: the one that carries their vote tag. 0 = not here.
        StringId64 PartnerBody()
        {
            for (NetPlayer& p : NetPlayers::Remotes()) if (p.spawned) return p.npcSid;
            return 0;
        }

        // the top line: the boards-differ warning, why the partner isn't here yet, or the partner's pick while their character
        // isn't in our Hideout. Else votes show as tags beside the voters (DrawVoteTags) and as checks on the board cards
        // (DrawWorldBoardChecks).
        void DrawVoteBanner()
        {
            if (g_boardPage && coop::encvote::FollowsPeerPick(g_vote, g_vote.peer.card, true)
                && g_vote.View() != coop::encvote::Banner::BoardDiverged) {   // it may look burned here (TickFollowPeerPick)
                char label[96];
                CardLabel(g_vote.peer.card, label, sizeof(label), true);
                DebugDrawCommon::DrawRectangle(120.f, 64.f, 1160.f, 112.f, _rgba(8, 8, 8, 210));
                DebugDrawCommon::DrawTextPrintV(148.f * VoteTextScale(), 78.f, 0.7f, _rgb(245, 245, 245), "Partner picked %s - select it to agree, even if it looks burned", label);
                return;
            }
            if (g_vote.View() != coop::encvote::Banner::BoardDiverged) {
                char line[160];
                uint32_t ink = _rgb(245, 245, 245);
                if (g_hideoutWait.shown != coop::encvote::HideoutWait::None)           // the partner is not at the board yet
                    coop::encvote::FormatHideoutWait(line, sizeof(line), g_hideoutWait.shown, VotePartner());
                else if (coop::encvote::ShowAwayVote(g_vote, PartnerBody() != 0)) {
                    const bool both = g_vote.local.active && g_vote.local.card == g_vote.peer.card;
                    char label[96];
                    CardLabel(g_vote.peer.card, label, sizeof(label), true);
                    coop::encvote::FormatAwayVote(line, sizeof(line), label, both);
                    ink = both ? kInkBoth : LocalIsHostForVote() ? kInkClient : kInkHost;
                }
                else return;
                DebugDrawCommon::DrawRectangle(120.f, 64.f, 1160.f, 112.f, _rgba(8, 8, 8, 210));
                DebugDrawCommon::DrawTextPrintV(148.f * VoteTextScale(), 78.f, 0.7f, ink, "%s", line);
                return;
            }
            const float x = VoteTextScale();
            DebugDrawCommon::DrawRectangle(120.f, 64.f, 1160.f, 112.f, _rgba(8, 8, 8, 210));
            const bool runsDiffer = g_vote.local.depth >= 0 && g_vote.peer.depth >= 0 && g_vote.local.depth != g_vote.peer.depth;
            DebugDrawCommon::DrawTextPrintV(148.f * x, 76.f, 0.85f, _rgb(255, 170, 140), "%s",
                runsDiffer ? "WARNING: your runs are at different encounters - start a new run" : "WARNING: your encounter boards differ - votes cannot launch");
        }

        // Chest height, just right of the body, like the name tag but beside the character.
        void DrawVoteTagFor(StringId64 who, const char* text, uint32_t ink, const Vector3& camPos, float fx, float fy, float fz)
        {
            if (!who || !ENTITY::DOES_EXIST(who)) return;
            Vector3 chest = LOCATOR::GET_TRANSFORM(who).Position;
            chest.y += 1.3f;
            const float dx = chest.x - camPos.x, dy = chest.y - camPos.y, dz = chest.z - camPos.z;
            const float dist = std::sqrt(dx * dx + dy * dy + dz * dz);
            if (dist > 40.0f || dx * fx + dy * fy + dz * fz <= 0.0f) return;
            const Vector2 s = SYSTEM::WORLD_TO_SCREEN(chest);
            if (!std::isfinite(s.x) || !std::isfinite(s.y) || s.x < 0.0f || s.x > 1280.0f || s.y < 0.0f || s.y > 720.0f) return;
            const float scale = dist < 12.0f ? 0.6f : 0.5f;
            const vec2 sz = DebugDrawCommon::GetTextWidthHeight(text, scale);
            const float side = std::clamp(190.0f / (std::max)(dist, 0.5f), 10.0f, 160.0f);   // ~0.3 m right of the body centre
            DebugDrawCommon::DrawTextPrintV(s.x * VoteTextScale() + side, s.y - sz.y * 0.5f, scale, ink, "%s", text);
        }

        void DrawVoteTags()
        {
            if (g_boardPage) return;                 // the board covers the world; the card checks show the votes there
            const auto view = g_vote.View();
            if (view == coop::encvote::Banner::None || view == coop::encvote::Banner::BoardDiverged) return;
            const uintptr_t camLoc = CAMERA::GET_CAMERA_LOCATOR();
            if (!camLoc) return;
            const Vector3 camPos = LOCATOR::GET_LOCATOR_POSITION(camLoc);
            const Quaternion cq = LOCATOR::GET_LOCATOR_ROTATION(camLoc);
            const float fx = 2.0f * (cq.x * cq.z + cq.w * cq.y);
            const float fy = 2.0f * (cq.y * cq.z - cq.w * cq.x);
            const float fz = 1.0f - 2.0f * (cq.x * cq.x + cq.y * cq.y);
            const bool host = LocalIsHostForVote();
            const bool both = g_vote.local.active && g_vote.peer.active && g_vote.local.card == g_vote.peer.card;
            char label[96], tag[128];
            if (g_vote.local.active) {
                CardLabel(g_vote.local.card, label, sizeof(label));
                coop::encvote::FormatVoteTag(tag, sizeof(tag), label, both);
                DrawVoteTagFor(SID("player"), tag, host ? kInkHost : kInkClient, camPos, fx, fy, fz);
            }
            if (g_vote.peer.active) {
                CardLabel(g_vote.peer.card, label, sizeof(label), true);
                coop::encvote::FormatVoteTag(tag, sizeof(tag), label, both);
                DrawVoteTagFor(PartnerBody(), tag, host ? kInkClient : kInkHost, camPos, fx, fy, fz);
            }
        }

        // A check from two text strokes, a short "\" then a tall "/", outlined in black so it reads on
        // the photo. Our text font has no check glyph and the overlay rectangles use another space.
        void DrawCheck(float x, float y, float size, uint32_t ink)
        {
            const float sShort = size * 0.6f;
            const vec2 a = DebugDrawCommon::GetTextWidthHeight("\\", sShort);
            const vec2 b = DebugDrawCommon::GetTextWidthHeight("/", size);
            const float ax = x, ay = y + (b.y - a.y);
            const float bx = x + a.x * 0.7f, by = y;
            const uint32_t dark = _rgba(0, 0, 0, 230);
            for (int ox = -2; ox <= 2; ox += 2)
                for (int oy = -2; oy <= 2; oy += 2) {
                    if (!ox && !oy) continue;
                    DebugDrawCommon::DrawTextPrintV(ax + ox, ay + oy, sShort, dark, "\\");
                    DebugDrawCommon::DrawTextPrintV(bx + ox, by + oy, size, dark, "/");
                }
            for (int t = 0; t < 2; ++t) {            // two passes 1 unit apart = a bolder stroke
                DebugDrawCommon::DrawTextPrintV(ax + t, ay, sShort, ink, "\\");
                DebugDrawCommon::DrawTextPrintV(bx + t, by, size, ink, "/");
            }
        }

        // s5: the 3D cork-board photo of card i: ss-map-table-fg-controller spawns one per card from the multi-spawn
        // spawner "obj-map-table-fg-photo-1"; the board HUD (ss-map-table) attaches its card widgets to
        // (string-to-symbol (format "obj-map-table-fg-photo-1-%d" encounter-index)), so we use the same names.
        StringId64 WorldPhotoSid(int i)
        {
            static StringId64 s_sid[kMaxPhotos] = {};
            if (i < 0 || i >= kMaxPhotos) return 0;
            if (!s_sid[i]) {
                char name[40];
                snprintf(name, sizeof name, "obj-map-table-fg-photo-1-%d", i);
                s_sid[i] = ToStringId64(name);
            }
            return s_sid[i];
        }

        // Project the actual pin during the whole zoom and on both sides of the
        // page transition. The GUI photo bounds move independently of the pin.
        void DrawWorldBoardChecks()
        {
            const auto view = g_vote.View();
            if (view == coop::encvote::Banner::None || view == coop::encvote::Banner::BoardDiverged) return;
            const uintptr_t camLoc = CAMERA::GET_CAMERA_LOCATOR();
            if (!camLoc) return;
            const Vector3 cam = LOCATOR::GET_LOCATOR_POSITION(camLoc);
            const Quaternion cq = LOCATOR::GET_LOCATOR_ROTATION(camLoc);
            const float fx = 2.0f * (cq.x * cq.z + cq.w * cq.y);
            const float fy = 2.0f * (cq.y * cq.z - cq.w * cq.x);
            const float fz = 1.0f - 2.0f * (cq.x * cq.x + cq.y * cq.y);
            const bool host = LocalIsHostForVote();
            const float vs = VoteTextScale();
            const int cards[] = {g_vote.local.active ? g_vote.local.card : -1,
                                 g_vote.peer.active ? g_vote.peer.card : -1};
            for (int pick = 0; pick < 2; ++pick) {
                const int i = cards[pick];
                if (i < 0 || i >= kMaxPhotos || (pick && i == cards[0])) continue;
                const auto m = coop::encvote::CardMark(g_vote, i, host);
                if (m == coop::encvote::Mark::None || !ENTITY::DOES_EXIST(WorldPhotoSid(i))) continue;
                const Vector3 p = LOCATOR::GET_TRANSFORM(WorldPhotoSid(i)).Position;
                const float dx = p.x - cam.x, dy = p.y - cam.y, dz = p.z - cam.z;
                const float dist = std::sqrt(dx * dx + dy * dy + dz * dz);
                // shortcut: no occlusion test (is-object-visible? only reads the hidden flag); 7 m keeps it to the board room
                if (dist > 7.0f || dx * fx + dy * fy + dz * fz <= 0.0f) continue;
                Vector3 up = p;
                up.y += 0.1f;
                const Vector2 s0 = SYSTEM::WORLD_TO_SCREEN(p), s1 = SYSTEM::WORLD_TO_SCREEN(up);
                if (!std::isfinite(s0.x) || !std::isfinite(s0.y) || !std::isfinite(s1.y)) continue;
                const float ppm = std::fabs(s0.y - s1.y) * 10.0f;     // 720-space pixels per metre at the photo
                const auto mark = coop::encvote::ProjectMark(s0.x, s0.y, ppm, vs);
                if (!mark.size) continue;
                const float size = mark.size;
                const vec2 b = DebugDrawCommon::GetTextWidthHeight("/", size);
                const float x = mark.x - b.x * 1.6f, y = mark.y;
                if (x < 0.f || mark.x > 1280.f * vs || y + b.y > 720.f) continue;
                const uint32_t ink = m == coop::encvote::Mark::Host ? kInkHost : m == coop::encvote::Mark::Client ? kInkClient : kInkBoth;
                DrawCheck(x, y, size, ink);
            }
        }

        void DrawBarrierBanner()
        {
            const char* line = nullptr;
            if (g_barrier.state == coop::barrier::State::WaitingForPeer)
                line = "Loading encounter - waiting for partner...";
            else if (g_barrier.state == coop::barrier::State::HoldingHeadStart)
                line = "Partner ready - preparing wave (0.8s)...";
            else
                return;
            const float x = VoteTextScale();
            DebugDrawCommon::DrawRectangle(120.f, 64.f, 1160.f, 112.f, _rgba(8, 8, 8, 210));
            DebugDrawCommon::DrawTextPrintV(148.f * x, 76.f, 0.85f, _rgb(245, 245, 245), "%s", line);
        }

        // nothing of ours may show: the fight is won, a boss cinematic, our own pause menu, photo mode or tutorial card. The partner's pause only
        // holds our clock (g_barrierFrozen): it stays.
        bool HudFree()
        {
            return !g_localPause.menu && !g_ourCard && (g_barrierFrozen || !TIME::IS_GAME_PAUSED()) && !coop::enemies::EncounterDecided() && !coop::enemies::BossIgcActive();
        }

        // The line over a downed player, nullptr when he isn't down, the run ends or nothing may show
        const char* DownedLine(bool self)
        {
            const char* line = downed::ui::TagLine(self);
            return line && HudFree() ? line : nullptr;
        }

        // The game's own hold button over the downed partner's body, as script function D046025F287A5085 shows it, or on the back of the enemy we
        // can pull off him. Its script needs the progress every frame, without it the button leaves by itself.
        void DrawRevivePrompt()
        {
            static bool s_full = false;
            static float s_retryAt = 0.0f;
            const float hold = downed::PartnerRevive();
            const bool done = hold >= 1.0f;
            if (!done) s_full = false;
            const StringId64 foe = HudFree() ? downed::PullPrompt() : 0;
            if (!foe && (s_full || !(done || downed::Reviving() || downed::CanStartRevive()) || !DownedLine(false))) return;
            const StringId64 on = foe ? foe : downed::PartnerCopy();
            const uintptr_t owner = on ? static_cast<uintptr_t>(DcManager::LookupObject(on)) : 0;
            if (!owner) return;
            const uint64_t id = g_clock >= s_retryAt && GameWidgetsOk()
                ? ShowGameWidgetRaw(0x6818B9ED8BCC1F25ull, "pc/button-prompt/button-hold-pc", owner, foe ? SID("targChest") : 0, foe ? 0.0f : 0.45f, 6, 0.0f) : 0;   // 0 = where the body lies: beside the ring over the head; targChest: dogs have no spined
            static int s_told = -1;
            if (s_told != (id != 0)) {
                s_told = id != 0;
                TO1_LOG("[revive] the prompt is %s\n", id ? "the game's hold button" : "the interact icon: the hold button is not there");
            }
            if (!id) {
                if (g_clock >= s_retryAt) s_retryAt = g_clock + 5.0f;   // no error print of the game every frame
                DC::Call<"hud-draw-interactable-on-object-aux">(SID("interact-default"), on, foe ? SID("targChest") : SID("headb"), 0ull, 0ull, 0ull);
                return;
            }
            s_full = done;                                 // 1 starts the success fill, so it is said once; a hold let go above 0.9 would play it too
            DC::Call<"send-event">(0x7D97DA85FC130106ull, id, DC::Call<"new-boxed-value">(static_cast<uint64_t>(BoxedValueType::kSymbol), SID("interact-default-hold")));
            DC::Call<"send-event">(0xEDFF81660D8CA1B5ull, id, DC::Call<"new-boxed-value">(static_cast<uint64_t>(BoxedValueType::kF32), done ? 1.0f : (std::min)(hold, 0.89f)));
        }

        // our own down: the time left (red) or the partner's hold (white), and who can help
        void DrawDownedBanner()
        {
            const char* line = DownedLine(true);
            if (!line) return;
            const float hold = downed::SelfRevive(), vs = VoteTextScale();
            const uint32_t color = hold > 0.0f ? _rgb(240, 240, 240) : _rgb(255, 80, 80);
            const vec2 t = DebugDrawCommon::GetTextWidthHeight(line, 0.85f);
            DebugDrawCommon::DrawTextPrintV(640.f * vs - t.x * 0.5f, 500.f, 0.85f, color, "%s", line);
            DebugDrawCommon::DrawRectangle(539.f, 530.f, 741.f, 536.f, _rgba(8, 8, 8, 190));
            DebugDrawCommon::DrawRectangle(540.f, 531.f, 540.f + 200.f * (hold > 0.0f ? hold : downed::SelfShare()), 535.f, color);
            char sub[96];
            snprintf(sub, sizeof sub, "%s %s", VotePartner(), hold > 0.0f ? "is helping you up" : "can help you up");
            const vec2 u = DebugDrawCommon::GetTextWidthHeight(sub, 0.5f);
            DebugDrawCommon::DrawTextPrintV(640.f * vs - u.x * 0.5f, 540.f, 0.5f, _rgb(235, 235, 235), "%s", sub);
        }

        // our pause menu, the results or a black screen: no names over them (a missing native is NaN: not black)
        bool NamesCovered() { return InNoReturn() && (g_localPause.menu || ScoreScreenPose() || floatFromUint64(DC::Call<"get-black-fade">()) > 0.9f); }

        // Psychies: the lobby lives on the MULTIPLAYER page, so the status line only shows while a
        // co-op session is running in game (partner and ping), plus short in-game messages. The
        // menus show nothing. overlay=0 hides it all. The Hideout vote line and the
        // encounter load-barrier line are the exceptions: each draws while that
        // screen is up, including while a menu page is up. The name tags have their own setting; what
        // belongs to a downed player always shows.
        void DrawOverlay(float dt)
        {
            if (!g_boardPage) {
                if (!NamesCovered()) DrawNameTags();
                DrawRevivePrompt();
                DrawDownedBanner();
            }
            downed::ui::Tick(g_barrierFrozen ? 0.0f : dt);   // 0 while the game stands still
            if (!g_cfg.overlay) return;
            if (InNoReturnHub()) { DrawVoteBanner(); DrawVoteTags(); DrawWorldBoardChecks(); }
            DrawBarrierBanner();
            const bool inGame = FramePlayerExists();   // cached per coop tick
            if (!inGame || coop::mpmenu::PageOpen()) return;
            if (net::session::IsRunning() && (net::session::IsConnected() || PartnerInRun())) {   // not for a host who plays alone, or whose friend waits in the lobby
                const char* state = net::session::IsConnected() ? "connected" : "connecting...";
                char who[96] = "";
                char ping[32] = "";
                for (NetPlayer& p : NetPlayers::Remotes()) {
                    if (!who[0] && p.DisplayName()[0]) snprintf(who, sizeof(who), " to %s", p.DisplayName());
                    if (p.PingMs() >= 0) { snprintf(ping, sizeof(ping), " - ping %d ms", p.PingMs()); break; }
                }
                char line[256];
                snprintf(line, sizeof(line), "CO-OP: %s%s%s", state, net::session::IsConnected() ? who : "", ping);
                DebugDrawCommon::DrawTextPrintV(20.0f, 20.0f, 0.6f, _rgb(235, 235, 235), "%s", line);
            }
            if (g_flash[0] && g_clock < g_flashUntil && (g_flashAnywhere || (InNoReturn() && RunIsCoop())))
                DebugDrawCommon::DrawTextPrintV(20.0f, 40.0f, 0.6f, _rgb(255, 210, 120), "%s", g_flash);
        }
    }

    uint32_t NextLoadingEpoch()
    {
        return PartnerInRun() ? g_barrier.NextEpoch() : 0u;
    }

    bool InNoReturn()
    {
        return CurrentWorld() == SID("world-rogue");
    }

    bool InNoReturnHub()
    {
        if (currentQueries && currentQueries->hub >= 0) return currentQueries->hub != 0;
        TaskId cur;
        const bool hub = InNoReturn() && CurrentTask(cur) && cur.node == SID("t2r-hub-proto");
        if (currentQueries) currentQueries->hub = hub;
        return hub;
    }

    uint32_t HostBoardRules()
    {
        if (!g_boardStatHook || !coop::lobby::IsLobbyHost() || !coop::lobby::PartnerId()) return 0;
        uint32_t rules = encvote::kBoardValid;
        for (unsigned i = 0; i < 16; ++i) {
            uint64_t value = 0;
            if (g_boardStatHook.fastcall<uint64_t*>(&value, 1, &encvote::kBoardStats[i]) != &value) return 0;
            if (value) rules |= 1u << i;
        }
        TO1_LOG("[board] our unlocks as the board rules: %05X\n", rules);
        return rules;
    }

    void ArmNoReturnSetup(uint32_t seed, uint8_t difficulty, bool guestBlock)
    {
        // Wait until co-op is chosen. Installing at process boot would take
        // the shared hook addresses away from the legacy multiplayer menu.
        net::hooks::InstallCoopHooks(false);
        if (!seed) seed = 1;
        g_coopNrSeed.store(seed, std::memory_order_relaxed);
        g_coopNrDiff = difficulty;
        g_nrDiffApplied = false;
        g_ownSetup = !guestBlock;
        g_otherRun = 0;
        if (guestBlock) {
            g_guestRunActive = true;
            g_blockSaves.store(true, std::memory_order_relaxed);
        }
    }

    void NoteGuestRunLoads(bool guestFlow) { if (guestFlow || g_guestRunActive) g_guestRunInMemory = true; }

    // The save latch outlives the co-op run: it does not make a later run of our own the host's.
    namespace { uint32_t RunSeed(); }   // below
    bool RunIsCoop()
    {
        return coop::lobby::IsLobbyHost() || (g_guestRunInMemory && !g_ownSetup && !coop::mpmenu::OwnRun() && (!g_otherRun || g_otherRun != RunSeed()));
    }

    bool SaveBlockReady()   // every save writer is hooked
    {
        return g_hkSaveRequest && g_hkWriteGameData && g_hkSaveNote;
    }

    // the borrowed latch is read directly (g_blockSaves follows it only at the next coop::Tick)
    bool SavesBlocked()
    {
        return g_blockSaves.load(std::memory_order_relaxed) || coop::nrgate::BorrowedRun();
    }

    bool NativeResumeBlocked()   // this game holds a run that is not ours to resume natively
    {
        return g_guestRunActive || g_guestRunInMemory || coop::nrgate::BorrowedRun();
    }

    void ClearNoReturnSetup()
    {
        ClearNoReturnLaunch();
        g_hostNode = 0;
    }

    namespace { void TickPendingHurts(); void TickPlacedItems(); void TickPoseStream(); void TickNoReturnDeath(); void TickCoopDifficulty(float dt); void TickWavePlaces(); void TickBossView(); bool LosClockStopped(); void TickBackpack(); void TickWorkbench(); void TickFlame(); }   // below (+ TickWorkbench,: + TickFlame)
    namespace { void TickNoisemaker(); }
    namespace { long g_poseRx[kMaxNetPlayers] = {}; }   // partner poses received since the last [partner] line
    namespace { int64_t g_perfPart[3] = {}; }   // QPC ticks of NetTick's parts since the last frame's [perf] step
    namespace {
        int64_t g_subSpikeTicks = 0;   // one step of our tick this long (50 ms) logs a line at once
        int g_subSpikes = 0;           // such lines since the last [perf] line (at most 8)
        template<class F> void TimeSub(const char* label, F&& f)
        {
            LARGE_INTEGER a, b;
            QueryPerformanceCounter(&a);
            f();
            QueryPerformanceCounter(&b);
            const int64_t t = b.QuadPart - a.QuadPart;
            if (!g_subSpikeTicks) { LARGE_INTEGER f0; QueryPerformanceFrequency(&f0); g_subSpikeTicks = f0.QuadPart / 20; }
            if (t >= g_subSpikeTicks && g_subSpikes < 8 && net::session::IsRunning()) {
                ++g_subSpikes;
                TO1_LOG("[perf] our step %s took %.0f ms in one frame\n", label, static_cast<double>(t) * 50.0 / static_cast<double>(g_subSpikeTicks));
            }
        }
    }
#define PERF_SUB(label, ...) TimeSub(label, [&] { __VA_ARGS__; })
    void NotePerfTicks(int part, int64_t qpcTicks) { if (part >= 0 && part < 3) g_perfPart[part] += qpcTicks; }
    namespace { void TickStartSpot(); }

    namespace {
        // His pose brings the body down, but the copy's own collider stays a standing capsule: an invisible post in the reviver's way.
        // Shots use the joints' hit bodies.
        void TickDownedCopyBody()
        {
            static StringId64 s_off = 0;
            static float s_next = 0.0f;
            const StringId64 copy = downed::PartnerState() == downed::State::Down ? downed::PartnerCopy() : 0;
            if (s_off && s_off != copy) {
                if (ENTITY::DOES_EXIST(s_off)) DC::Call<"npc-enable-character-collider">(s_off);
                s_off = 0;
            }
            if (!copy || (s_off && g_clock < s_next) || !ENTITY::DOES_EXIST(copy)) return;
            s_off = copy;
            s_next = g_clock + 1.0f;                       // again each second: the copy may have been made anew
            DC::Call<"npc-disable-character-collider">(copy);
        }
    }

    void Tick()
    {
        static bool init = false;
        if (!init) {
            init = true;
            LoadConfig();
            InstallLevelMgrCapture();
            InstallSaveBlock();
            InstallRogueSeedHooks();
            InstallScoreHook();
            coop::nrgate::Install();                 // trophy queue + skin seen
            net::hooks::InstallMeleeHook();
            net::hooks::InstallThrowHook();
            coop::audio::InstallVoxHook();
            coop::world::InstallHooks();            // drawer / safe animation + doors enemies open
            coop::mpmenu::Install();
            InstallEncounterVote();
            coop::nrlook::Init();                   // SafeRW Look2 / IsActorLoaded probes
            to1log::HookSummary();
        }

        FrameQueries frameQueries;
        PERF_SUB("TickWarmup", (void)FramePlayerExists(); (void)CurrentWorld());   // names the first engine calls of the frame (cached for the steps below)
        PERF_SUB("TickHideoutBuddyLevel", TickHideoutBuddyLevel());   // timed for [perf-sub]

        const float dt = TIME::GET_DELTA_TIME();
        // Co-op timers (where-I-am broadcasts, joining, status) run on real time when the game's
        // own clock stands still -- pause menu, tabbed out -- so a partner can join a paused host.
        {
            static LARGE_INTEGER s_freq{}, s_last{};
            LARGE_INTEGER now; QueryPerformanceCounter(&now);
            if (!s_freq.QuadPart) { QueryPerformanceFrequency(&s_freq); s_last = now; }
            const float realDt = static_cast<float>(static_cast<double>(now.QuadPart - s_last.QuadPart) / static_cast<double>(s_freq.QuadPart));
            s_last = now;
            if (dt > 0.0f && dt < 1.0f) g_clock += dt;
            else if (realDt > 0.0f && realDt < 1.0f) g_clock += realDt;
            // frame rate and our share of it while a session runs, one line per minute of frames
            static int s_pfFrames = 0;
            static double s_pfSum = 0.0;
            static float s_pfWorst = 0.0f;
            static int64_t s_pmSum = 0, s_pmWorst = 0;   // our main-thread time (NetTick's parts, noted by match.cpp for the previous frame)
            const int64_t pmFrame = g_perfPart[0] + g_perfPart[1] + g_perfPart[2];
            g_perfPart[0] = g_perfPart[1] = g_perfPart[2] = 0;
            const double msPerTick = 1000.0 / static_cast<double>(s_freq.QuadPart);
            if (!net::session::IsRunning()) s_pfFrames = 0;
            else if (frame::Stall(realDt))
                TO1_LOG("[perf] the game stood still for %.1f s (our code %.0f ms of it%s%s)\n", realDt, pmFrame * msPerTick,
                    GameFocused() ? "" : ", window not in front", FramePlayerExists() ? "" : ", loading");
            else if (realDt > 0.0f && realDt < 1.0f) {
                ++s_pfFrames; s_pfSum += realDt;
                s_pmSum += pmFrame;
                if (realDt > s_pfWorst) s_pfWorst = realDt;
                if (pmFrame > s_pmWorst) s_pmWorst = pmFrame;
                if (s_pfSum >= 60.0) {
                    TO1_LOG("[perf] last minute: %.0f fps, slowest frame %.0f ms | our code %.2f ms a frame, at most %.0f ms\n",
                        s_pfFrames / s_pfSum, s_pfWorst * 1000.0, s_pmSum * msPerTick / s_pfFrames, s_pmWorst * msPerTick);
                    s_pfFrames = 0;
                }
            }
            if (s_pfFrames == 0) {
                s_pfSum = 0.0; s_pfWorst = 0.0f;
                s_pmSum = s_pmWorst = 0;
                g_subSpikes = 0;
            }
        }

        if (GameFocused() && Pressed(VK_F6) && !(GetAsyncKeyState(VK_SHIFT) & 0x8000)
            && (net::session::IsRunning() || coop::lobby::InLobby())) {   // F6: leave the session and the lobby
            StopSession();
            coop::link::SayBye();
            coop::lobby::Leave();
        }

        // PERF_SUB(name, call) = the same call, timed for [perf-sub] / [perf-spike]
        PERF_SUB("LogWhereWeAre", LogWhereWeAre());
        // separate Steam, link and game work without double-counting their timings.
        PERF_SUB("lobby::Tick", coop::lobby::Tick(g_clock, net::session::IsRunning(), net::session::IsRunning() && net::session::IsHost(), [] {
            const bool player = FramePlayerExists();
            return coop::lobby::AcceptInvite(player, InNoReturn() && (RunIsCoop() || coop::mpmenu::InCoopFlow()), !player && MENU2::GET_TOP_PAGE_IN_STACK(MenuStack::main) != 0);
        }));
        PERF_SUB("link::Tick", coop::link::Tick(GetTickCount64()));
        PERF_SUB("TickEncounterVote", TickEncounterVote());
        PERF_SUB("TickBoardMarks", TickBoardMarks());
        PERF_SUB("TickEncounterBarrier", TickEncounterBarrier());
        PERF_SUB("TickSharedPause", TickSharedPause());
        PERF_SUB("TickRunDigest", TickRunDigest());
        PERF_SUB("TickScore", TickScore());
        PERF_SUB("SteamLobbyTick", SteamLobbyTick());
        PERF_SUB("mpmenu::Tick", coop::mpmenu::Tick(GetTickCount64()));        // Psychies: the MULTIPLAYER row and page
        if (FramePlayerExists() && InNoReturn())
            coop::link::SetPhase(RunIsCoop() ? coop::link::Phase::InRun : coop::link::Phase::InLobby);   // our own run is not the host's
        PERF_SUB("TrackNoReturnTask", TrackNoReturnTask());
        PERF_SUB("world::Tick", coop::world::Tick(dt));
        PERF_SUB("loot::Tick", coop::loot::Tick(dt));     // SHARED LOOT (host toggle): one host loot layout in No Return encounters
        PERF_SUB("TickWhereHost", TickWhereHost());
        PERF_SUB("TickNoReturnDeath", TickNoReturnDeath());
        PERF_SUB("TickCoopDifficulty", TickCoopDifficulty(dt));                        // CO-OP DIFFICULTY (host row) raises the encounter intensity
        PERF_SUB("downed::Tick", coop::downed::Tick(dt > 0.0f && dt < 1.0f && !LosClockStopped() ? dt : 0.0f));   // as g_clock, but it stands with the game
        PERF_SUB("TickWavePlaces", TickBossView(); TickWavePlaces());                                  // waves come in away from both players
        PERF_SUB("nrlook::Tick", coop::nrlook::Tick());
        PERF_SUB("TickPendingHurts", TickPendingHurts());
        PERF_SUB("TickPlacedItems", TickPlacedItems());
        PERF_SUB("TickNoisemaker", TickNoisemaker());
        PERF_SUB("TickStartSpot", TickStartSpot());                    // align different encounter starts only
        PERF_SUB("PoseRigChecks",   // was the head of TickPoseStream; timed apart from the 30 Hz send
            NetTickPoseSelection();      // sender: which joints of our rig go on the wire (rebuilt when our rig changes)
            for (NetPlayer& p : NetPlayers::Remotes())   // receiver: each live puppet's joint-name map (rebuilt when its rig or the sender's names change)
                NetTickPoseMapFor(p.netSlot, p.npcSid));
        PERF_SUB("TickPoseStream", TickPoseStream());
        PERF_SUB("TickDownedCopyBody", TickDownedCopyBody());
        PERF_SUB("TickBackpack", TickBackpack());                     // connected only
        PERF_SUB("TickWorkbench", TickWorkbench());                    // hideout workbench lamp + table weapon (connected)
        PERF_SUB("TickFlame", TickFlame());                        // partner flamethrower fire + flame balls (connected)
        // event-driven weapon upgrade sync (27 bytes + attachment bitmask), sent only on swap / upgrade change
        {
            static float s_nextModsPoll = 0.0f;
            static uint64_t s_lastModsWpn = 0;
            static uint64_t s_lastModsMask = 0;
            static uint64_t s_lastModsLook = 0;
            static uint8_t s_lastMods[kCoopWeaponModBytes] = {};
            static bool s_wasConn = false;
            static uint64_t s_modsRoute = 0;               // a link replaced within one frame: the partner has forgotten our upgrades
            const auto route = net::session::ConnectionGeneration();
            if (s_modsRoute != route) { s_modsRoute = route; s_wasConn = false; }
            const bool conn = net::session::IsConnected() && FramePlayerExists();
            if (!conn) {
                s_wasConn = false;
                s_lastModsWpn = 0;
                s_lastModsMask = 0;
            }
            else if (g_clock >= s_nextModsPoll || !s_wasConn) {
                s_nextModsPoll = g_clock + 0.2f;
                const uintptr_t me = static_cast<uintptr_t>(DcManager::LookupObject(SID("player")));
                const uint64_t held = me ? net::engine::GetPlayerWeaponId(me) : 0;
                const uintptr_t wpn = (me && held) ? net::engine::GetCharacterWeaponGuarded(me) : 0;
                uint8_t mods[kCoopWeaponModBytes] = {};
                uint64_t mask = 0;
                if (wpn && net::engine::ReadWeaponModsGuarded(wpn, held, mods, &mask)) {
                    const uint64_t look = Rd<uint64_t>(wpn + 0x550);   // its look = our gun skin (Weapon init exe+1164A00)
                    if (!s_wasConn || held != s_lastModsWpn || mask != s_lastModsMask || look != s_lastModsLook
                        || std::memcmp(mods, s_lastMods, kCoopWeaponModBytes) != 0) {
                        CoopWeaponModsEvent evt{};
                        evt.weaponId = held;
                        evt.attachMask = mask;
                        evt.look = look;
                        std::memcpy(evt.mods, mods, kCoopWeaponModBytes);
                        net::session::SendEvent(NEVT_COOP_WEAPON_MODS, evt);
                        s_lastModsWpn = held;
                        s_lastModsMask = mask;
                        s_lastModsLook = look;
                        std::memcpy(s_lastMods, mods, kCoopWeaponModBytes);
                        s_wasConn = true;
                    }
                }
            }
        }
        PERF_SUB("callouts::Tick", coop::callouts::Tick());
        PERF_SUB("audio::Tick", coop::audio::Tick());
        PERF_SUB("TickPartnerAnimDiag", TickPartnerAnimDiag());

        // Guest save block: on while joined to someone else's game, from the moment the guest
        // takes START (before the session exists). The host is not blocked.
        const bool sessionGuest = net::session::IsRunning() && !net::session::IsHost();
        // a host quit / link drop leaves the lobby, which clears g_guestRunActive (ClearNoReturnLaunch) while the
        // guest is still in the host's run ("saving back ON" at 20:24:49, then the run-fail rogue-save, rogue-run-complete
        // autosave and the Hideout rogue-set-run-active(1) save all reached Save_Request exe+1E38290 unblocked). The latch holds
        // until a campaign world or a restart: the menu never brings the guest's own run back (init-run resumes the run in
        // memory; after a run end generate-run sets rogue-set-run-active(1) in the Hideout), so a No Return save there would
        // still overwrite the guest's own run. A restart loads the guest's untouched disk save.
        if (g_guestRunInMemory && !sessionGuest && !g_guestRunActive) {
            static bool s_told = false;
            if (FramePlayerExists() && !InNoReturn()) {
                g_guestRunInMemory = false;
                s_told = false;
                TO1_LOG("[save] back in your own game: saving may go on\n");
            }
            else if (!s_told) {
                s_told = true;
                TO1_LOG("[save] saving stays OFF: this game still holds the host's run (a restart brings your own back)\n");
                Flash("Saving stays off until you restart the game - your own save is safe", true);
            }
        }
        coop::nrgate::Tick(InNoReturn());
        g_waveLookOn.store(InNoReturn() && RunIsCoop(), std::memory_order_relaxed);
        const bool borrowed = coop::nrgate::BorrowedRun();   // never clears in-process (stats stay in memory)
        const bool block = sessionGuest || g_guestRunActive || g_guestRunInMemory || borrowed;   // latch
        if (block != g_blockSaves.load(std::memory_order_relaxed)) {
            g_blockSaves.store(block, std::memory_order_relaxed);
            TO1_LOG("[save] saving is %s\n", !block ? "ON"
                : borrowed ? "OFF (run with a borrowed character, until restart)"
                : "OFF (guest in the host's game)");
            if (borrowed) Flash("Locked character: saving and trophies stay off until you restart - your save is safe", true);
        }
        // the flash above fires on character select, where the overlay does not draw, and is gone after the
        // load. Say it once in the run and once on entering the Story / any other world: the latch blocks those saves too.
        static int s_borrowedTold = 0;   // 1 = told in No Return, 2 = told outside it
        if (borrowed && FramePlayerExists()) {
            const int where = InNoReturn() ? 1 : 2;
            if (s_borrowedTold != where) {
                s_borrowedTold = where;
                TO1_LOG("[save] borrowed character: saving and trophies stay off until restart (%s)\n", where == 1 ? "No Return" : "outside No Return");
                Flash(where == 1 ? "Locked character: saving and trophies stay off until you restart - your save is safe"
                    : "Saving and trophies are OFF until you restart the game - progress made now will NOT be saved", true);
            }
        }
        static int s_shownBlocked = 0;
        static const char* s_skipTold = "";
        const int blocked = g_savesBlocked.load(std::memory_order_relaxed);
        if (!block) s_shownBlocked = blocked;   // saving is on again: a save skipped earlier, in the menu, is no news
        if (blocked != s_shownBlocked && FramePlayerExists()) {   // no overlay without a player: tell it once there is one
            s_shownBlocked = blocked;
            const char* why = coop::nrgate::SaveSkipText(InNoReturn(), borrowed, sessionGuest || g_guestRunActive);
            // A run saves about 14 times a minute: each reason is said once, or it covers every other message.
            // Outside No Return progress is being lost: said at every save.
            if (!InNoReturn() || strcmp(why, s_skipTold) != 0) Flash(why, true);
            s_skipTold = why;
        }

        if (multiplayer && !net::session::IsRunning() && g_hooksOn) {
            // the session ended on its own (timeout / host left): drop back to plain campaign
            TO1_LOG("[coop] session ended\n");
            StopSession();
        }

        PERF_SUB("DrawOverlay", DrawOverlay(dt));
    }

    void OnWhere(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        if (senderSlot != 0 || net::session::IsHost() || size < sizeof(CoopWhereEvent)) return;   // host is slot 0
        CoopWhereEvent e;
        memcpy(&e, data, sizeof(e));
        if (!e.node || !e.task) return;
        // Difficulty sync: play on the host's difficulty; our own is put back when we leave
        // (StopSession). Our saves are blocked while joined, so it cannot overwrite our setting.
        if (e.difficulty <= kMaxDifficulty && InNoReturn() && ENTITY::DOES_EXIST(SID("player"))) {
            const uint64_t mine = DC::Call<"get-difficulty">();
            if (mine != e.difficulty && mine <= 0xFE) {
                if (g_guestOwnDifficulty < 0) g_guestOwnDifficulty = static_cast<int>(mine);
                DC::Call<"set-difficulty">(static_cast<uint64_t>(e.difficulty));
                TO1_LOG("[run] difficulty %llu -> the host's %u\n", static_cast<unsigned long long>(mine), e.difficulty);
                Flash("Difficulty set to the host's");
            }
        }
        const bool ff = (e.flags & kCoopWhereFriendlyFire) != 0;
        if (ff != g_hostFriendlyFire.exchange(ff, std::memory_order_relaxed))
            TO1_LOG("[coop] host's friendly fire: %s\n", ff ? "on" : "off");
        g_hostNode = e.node;
    }

    bool IsPlacedWithHost()
    {
        // The guest counts as placed when both games are in the encounter the host last reported.
        TaskId cur;
        return InNoReturn() && g_hostNode && ENTITY::DOES_EXIST(SID("player")) && CurrentTask(cur) && cur.node == g_hostNode;
    }


    bool FriendlyFire()
    {
        return net::session::IsHost() ? g_cfg.friendlyFire : g_hostFriendlyFire.load(std::memory_order_relaxed);
    }

    // Main thread, once a minute in a session: how the partner's copy was animated.
    void TickPartnerAnimDiag()
    {
        static float s_next = 0.0f;
        if (!net::session::IsRunning()) { s_next = g_clock + 60.0f; return; }
        if (g_clock < s_next) return;
        s_next = g_clock + 60.0f;
        for (NetPlayer& p : NetPlayers::Remotes()) {
            if (!p.spawned || p.netSlot < 0 || p.netSlot >= kMaxNetPlayers) continue;
            long ok = 0, fail = 0, torn = 0, hold = 0, native = 0, cOk = 0, cMiss = 0, fEmpty = 0;
            uint64_t ids[8] = {};
            NetTakeReplayStats(p.netSlot, &ok, &fail, &torn, &hold, &native);
            NetTakeClipStats(p.netSlot, &cOk, &cMiss, &fEmpty, ids);
            const long poses = std::exchange(g_poseRx[p.netSlot], 0), shown = NetTakePoseApplied(p.netSlot);
            long c = 0, m = 0, myC = 0, myM = 0;
            NetGetMoveStats(p.netSlot, &c, &m);
            NetGetMoveStats(-1, &myC, &myM);
            TO1_LOG("[partner] last minute: %ld poses received, shown on %ld frames | animation lists played %ld, refused %ld, clips missing %ld | "
                "memory moves so far: copy %ld caught, %ld missed, ours %ld caught, %ld missed\n", poses, shown, ok, fail, cMiss, c, m, myC, myM);
            if (cMiss) TO1_LOG("[partner] missing clips: %016llX %016llX %016llX %016llX\n", static_cast<unsigned long long>(ids[0]),
                static_cast<unsigned long long>(ids[1]), static_cast<unsigned long long>(ids[2]), static_cast<unsigned long long>(ids[3]));
        }
    }
    // ------------------------------------------------------------------ No Return: mutual wipe
    // wave 3: the host died, its game went to RUN FAILED, and the client played on alone.
    // the host says so once per encounter epoch (NEVT_COOP_HOST_DIED) and the client's own game
    // hears 'player-died, so its own fail flow runs. Its player stays on its feet (it used to drop dead: kill-player).
    // symmetric -- whichever player dies sends it, so both reach
    // RUN FAILED together. A run ended BY the event does not echo it back (MarkApplied +
    // g_nrDiedApplied). Nothing else is forced: no run-complete, no Hideout return, no task fail.
    namespace {
        coop::nrdeath::HostLatch g_nrHostDeath;   // our own death, sent once per epoch (both roles)
        uint32_t g_nrDiedPending = 0;      // a received partner-death epoch still to apply
        uint8_t  g_nrDiedWhy = 0;             // CoopHostDiedEvent::abandoned
        float    g_nrDiedAt = 0.0f;
        coop::nrdeath::KillRetry g_killRetry;
        uint32_t g_nrDiedApplied = 0;      // the epoch we ended for the partner's death
        uint32_t g_nrOutsideLogged = 0;    // epoch of the "dead, but not in an encounter" note
        float    g_failHereAt = -10.0f;    // when TickRunLost ended this run itself

        uint32_t RunSeed() { uint32_t seed = 0; return Rpm(g_base + kRvaRogue + 0x72CC, &seed, 4) ? seed : 0; }   // the same on both PCs
        bool RunGoesOn() { uint8_t going = 0; return Rpm(g_base + kRvaRogue + 0x80, &going, 1) && going; }

        bool DcTrue(uint64_t r) { return r != 0 && r != ~0ull; }   // a missing native answers ~0

        // falls / drowning / rope deaths broadcast 'player-died without Player::Die. ss-game-over-1 goes 'alive ->
        // 'game-over on it (and on a killed HOLDOUT buddy): a second run-failed signal beside player-already-dead?. Abandon Run too: it ends the run for both.
        constexpr StringId64 kGo = 0x0E2171AB60BEE12Bull, kGoOver = 0x1CFB832A152AA224ull;
        bool RunOver() { return ENTITY::DOES_EXIST(kGo) && static_cast<StringId64>(DC::Call<"get-script-state">(kGo)) == kGoOver; }
        static_assert(kGo == SID("ss-game-over-1") && kGoOver == SID("game-over"), "SIDs");
        // the end is on its way, RunOver() turns true a little later: his death waits here or was applied, or TickRunLost sent the event
        bool RunEnding()
        {
            const uint32_t epoch = coop::enemies::EncounterEpoch();
            return g_clock - g_failHereAt < 1.0f || (epoch && (g_nrDiedPending == epoch || g_nrDiedApplied == epoch));
        }
        // not a native but ss-game-over-1's own bool: its 'rogue-run-abandoned handler sets it, then go('game-over)
        bool RunAbandoned() { return DcTrue(DC::Call<"get-boolean">(SID("rogue-run-abandoned?"), kGo)); }

        // HOST: where the partner stands and looks, for hk_OnScreen, while a boss that calls reinforcements is there.
        void TickBossView()
        {
            coop::wavecopy::PartnerView v;
            if (InNoReturn() && !InNoReturnHub() && net::session::IsConnected() && net::session::IsHost()
                && (ENTITY::DOES_EXIST(0xA65B0C6C4DAF8BBAull) || ENTITY::DOES_EXIST(0xA397C8804D046593ull)))   // ss-super-slaver-fight-1, ss-archer-explosive-arrow-npc-1
                for (const NetPlayer& r : NetPlayers::Remotes()) if (r.spawned && r.hasState && r.State().health > 0.0f && r.Exists()) {
                    const PlayerNetState& s = r.State();
                    v = { true, { s.posX, s.posY, s.posZ }, { s.camPosX, s.camPosY, s.camPosZ },
                        { 2.0f * (s.camRotX * s.camRotZ + s.camRotW * s.camRotY), 2.0f * (s.camRotY * s.camRotZ - s.camRotW * s.camRotX),
                          1.0f - 2.0f * (s.camRotX * s.camRotX + s.camRotY * s.camRotY) } };   // camera +Z is forward
                }
            std::lock_guard<std::mutex> lk(g_wavePlacesLock);
            g_bossView = v;
        }

        // HOST: the places the next wave may use (wavecopy::WavePlaces), worked out while ss-wave-manager-1 picks its own: which regions
        // hold a player, and a ray from every spot to both cameras as its raycast-check does for its one player (spot + 1.4 m, mask 6147,
        // stopped before 0.9 = no free line). The list then stands until the whole wave is in; no partner = no list = the game's own pick.
        void TickWavePlaces()
        {
            constexpr StringId64 kWm = SID("ss-wave-manager-1"), kMe = SID("player");
            constexpr StringId64 kSpots = 0x2D7661AFEECF44C9ull, kRegions = 0x129B0447586D0CD8ull;      // symbol lists: every spot / region of the faction
            constexpr StringId64 kOpen = 0x80F4C52A6BDCA6BCull, kChosen = 0x95719EBD5D274866ull;       // regions it may use now, the one it took
            constexpr StringId64 kTogether = 0x32E94EADDED8F01Dull;                                    // bool: the whole wave from one region
            constexpr size_t kRaysPerFrame = 64;                                                       // the engine's ring holds 200 per frame
            struct Ray { size_t spot; uint8_t bit; uint64_t job; };
            static std::vector<coop::wavecopy::SpawnSpot> s_spots;
            static std::vector<Vector3> s_from;
            static std::vector<StringId64> s_regions;
            static std::vector<Ray> s_rays;
            static size_t s_next = 0;
            static uint32_t s_rnd = 0;

            const NetPlayer* p = nullptr;
            if (g_hkSpawnNpc && InNoReturn() && !InNoReturnHub() && net::session::IsConnected() && net::session::IsHost() && ENTITY::DOES_EXIST(kWm))
                for (const NetPlayer& r : NetPlayers::Remotes()) if (r.spawned && r.hasState && r.State().health > 0.0f && r.Exists()) p = &r;
            const StringId64 st = p ? static_cast<StringId64>(DC::Call<"get-script-state">(kWm)) : 0;
            if (st == SID("spawn-wave")) {
                static int s_waves = 0;
                if (std::exchange(s_next, 0) && (++s_waves <= 40 || s_waves % 20 == 0))      // 0 places = the game's own pick
                    TO1_LOG("[enemies] a wave comes in: %zu of %zu places suit both players (#%d)\n", g_wavePlaces.size(), s_spots.size(), s_waves);
                return;
            }
            const bool picking = st == SID("select-wave-npcs") || st == SID("select-spawn-regions") || st == SID("select-spawn-positions")
                || st == SID("raycast-check-spawn-positions");
            if (!picking && s_spots.empty()) return;
            const auto publish = [](std::vector<uint64_t> places) {
                std::lock_guard<std::mutex> lk(g_wavePlacesLock);
                g_waveSpots = s_spots;
                g_wavePlaces = std::move(places);
            };
            if (!picking) {
                s_spots.clear(); s_from.clear(); s_rays.clear(); s_next = 0;
                publish({});
                return;
            }

            const auto list = [](StringId64 var) {
                std::vector<StringId64> v;
                const uint64_t a = DC::Call<"get-symbol">(var, kWm);
                const int n = DC::BoolResult(a) ? static_cast<int32_t>(DC::Call<"darray-count">(a)) : 0;
                for (int i = 0; i < n && i < 256; ++i)
                    if (const uintptr_t box = DC::Call<"darray-at">(a, static_cast<uint64_t>(i)); San(box)) v.push_back(Rd<uint64_t>(box));
                return v;
            };
            if (s_spots.empty()) {
                s_regions = list(kRegions);
                if (s_regions.size() > 32) s_regions.resize(32);   // one bit each; the biggest arena has 14
                for (const StringId64 sid : list(kSpots)) {
                    const uintptr_t loc = LOCATOR::GET_SPAWNER_LOCATOR(sid);
                    Vector3 at{};
                    if (!LOCATOR::TRY_GET_LOCATOR_POSITION(loc, at)) continue;
                    uint32_t in = 0;
                    for (size_t r = 0; r < s_regions.size(); ++r) if (DC::BoolResult(DC::Call<"locator-in-region?">(loc, s_regions[r], kMe))) in |= 1u << r;
                    s_spots.push_back({ sid, in, 0, 0.0f });
                    s_from.push_back({ at.x, at.y + 1.4f, at.z });
                }
                s_rnd = static_cast<uint32_t>(GetTickCount64());
                if (s_spots.empty()) return;
            }

            const PlayerNetState& his = p->State();
            if (LosClockStopped()) s_rays.clear();         // no ray runs meanwhile
            else if (s_rays.empty() || net::engine::RayJobState(s_rays[0].job) != net::engine::kRayPending) {      // pending: a second tick in one frame
                for (const Ray& r : s_rays) {              // last frame's: readable for this frame only
                    const uint64_t raw = net::engine::RayJobState(r.job) == net::engine::kRayReadable ? DC::Call<"wait-raycast-t">(r.job) : 0;
                    if (!DC::BoolResult(raw)) continue;
                    const float t = floatFromUint64(raw);  // -1 = hit nothing
                    if (t >= 0.0f && t < 0.9f) s_spots[r.spot].hidden |= r.bit;
                    else s_spots[r.spot].hidden &= ~r.bit;
                }
                s_rays.clear();
                const Quaternion q{ 0.0f, 0.0f, 0.0f, 1.0f };
                const uint64_t eye[2] = { DC::Call<"camera-locator">(0), MEMORY::ALLOC_BOUND_FRAME({ his.camPosX, his.camPosY, his.camPosZ }, q) };
                for (size_t n = 0; n < kRaysPerFrame && n < 2 * s_spots.size(); ++n, ++s_next) {
                    const size_t i = s_next / 2 % s_spots.size(), who = s_next % 2;
                    const uint64_t from = MEMORY::ALLOC_BOUND_FRAME(s_from[i], q);
                    const uint64_t job = DC::BoolResult(from) && DC::BoolResult(eye[who]) ? DC::Call<"kick-raycast">(from, eye[who], who ? p->npcSid : kMe, 6147ull) : 0;
                    if (DC::BoolResult(job)) s_rays.push_back({ i, static_cast<uint8_t>(1u << who), job });
                }
            }

            const auto bit = [](StringId64 region) {
                const auto at = std::find(s_regions.begin(), s_regions.end(), region);
                return at == s_regions.end() ? 0u : 1u << (at - s_regions.begin());
            };
            uint32_t taken = 0, open = 0;
            // the spawn regions only answer for 'player, and the partner's body here is an NPC: ask for the place he stands on
            const uint64_t him = MEMORY::ALLOC_BOUND_FRAME({ his.posX, his.posY, his.posZ }, { 0.0f, 0.0f, 0.0f, 1.0f });
            for (const StringId64 r : s_regions)
                if (DC::BoolResult(DC::Call<"player-in-region?">(r, 2)) || (DC::BoolResult(him) && DC::BoolResult(DC::Call<"locator-in-region?">(him, r, kMe)))) taken |= bit(r);
            for (const StringId64 r : list(kOpen)) open |= bit(r);
            const uint32_t chosen = DcTrue(DC::Call<"get-boolean">(kTogether, kWm)) ? bit(DC::Call<"get-symbol">(kChosen, kWm)) : 0;
            const Vector3 me = LOCATOR::GET_TRANSFORM(kMe).Position;
            for (size_t i = 0; i < s_spots.size(); ++i) {
                const auto to = [&](float x, float y, float z) { return std::hypot(s_from[i].x - x, s_from[i].y - y, s_from[i].z - z); };
                s_spots[i].nearest = (std::min)(to(me.x, me.y, me.z), to(his.posX, his.posY, his.posZ));
            }
            publish(coop::wavecopy::WavePlaces(s_spots, chosen, open, taken, s_rnd));
        }

        // mode-specific cap-breaking & intensity-6 fills for CO-OP DIFFICULTY (runs in both solo and 2-PC,
        // excluding solo Daily Run; bosses excluded from wave/HP/speed/engager scaling).
        void TickCoopDifficulty(float dt)
        {
            constexpr StringId64 kWm              = 0x0FCC25C0CB675047ull;   // ss-wave-manager-1
            constexpr StringId64 kWmIntensity     = 0xCEF93DF859F605EAull;   // int 'encounter intensity' (1..6)
            constexpr StringId64 kWmTotalWaves    = 0x01C106F49395A698ull;   // int total wave count
            constexpr StringId64 kWmIntensityIdx  = 0xA2DAF2B622A5ECFDull;   // int intensity-group array index (0..5)
            constexpr StringId64 kWmEngagers      = 0x4046927F0EB6E142ull;   // int engager count (also restored on stop-engagers exit)
            constexpr StringId64 kWmStopEng       = 0x503D45B686F0E282ull;   // bool stop-engagers region active
            constexpr StringId64 kWmWaveNpcs      = 0x88F409F4BF0F056Aull;   // group of all wave-spawned NPCs
            constexpr StringId64 kWmFaction       = 0x30BFAD05B9FB096Eull;   // int faction, valid when kWmFactionOn (wave-manager-funcs 8F23214CE80A513E)
            constexpr StringId64 kWmFactionOn     = 0xC682097AD6DD2276ull;   // bool
            constexpr StringId64 kStSetup         = SID("setup-encounter-intensity");
            constexpr StringId64 kStSpawnCfg      = SID("setup-spawn-config");
            constexpr StringId64 kStCombat        = SID("setup-combat-params");
            constexpr StringId64 kStFetchReg      = SID("fetch-all-spawn-regions");
            constexpr StringId64 kStFetchPos      = SID("fetch-all-spawn-positions");
            constexpr StringId64 kStReady         = SID("ready-waiting");
            constexpr StringId64 kStDone          = SID("done");
            constexpr StringId64 kEvtSpawnNext    = SID("spawn-next-wave");

            constexpr StringId64 kAssaultMgr      = SID("ss-assault-manager-1");
            constexpr StringId64 kAssaultPrep     = SID("assault-preparation");
            constexpr StringId64 kAssaultRemWaves = 0xB4543A91E0345E6Aull;
            constexpr StringId64 kTlEnt           = 0x944B30354F09499Full;   // ss-modifier-time-limit entity
            // ASSAULT wave plan (ss-wave-manager 'select-wave-composition 9A80 / 'select-wave-npcs 7C98)
            constexpr StringId64 kWmGroups        = 0x84335FAD5E97BB40ull;   // symbol: intensity groups array {data, count}, 24 B each
            constexpr StringId64 kWmUnused        = 0xFDC4C8C377BAE464ull;   // symbol: darray of unused template indices (boxed i32)
            constexpr StringId64 kWmUsed          = 0x95B0EBA52417EDE3ull;   // symbol: darray of templates already played (= waves picked)
            constexpr StringId64 kWmRandomize     = 0x5F89BCA42A4FC333ull;   // bool: unused[rng % n] instead of unused[0]
            constexpr StringId64 kRngWaveComp     = 0x7DD172077595EB73ull;   // 'rng-wave-composition (one draw per wave, always)
            constexpr StringId64 kStRegions       = SID("select-spawn-regions");
            constexpr StringId64 kStPositions     = SID("select-spawn-positions");
            constexpr StringId64 kStRaycast       = SID("raycast-check-spawn-positions");
            constexpr StringId64 kStSpawnWave     = SID("spawn-wave");
            constexpr StringId64 kStAwareness     = SID("set-npc-awareness");

            constexpr StringId64 kHoMgr           = SID("ss-defense-manager-1");
            constexpr StringId64 kHoPrep          = SID("defense-preparation");
            constexpr StringId64 kHoTotal         = 0xC75D966632533F17ull;
            constexpr StringId64 kHoTgtB          = 0x9659C5907BABFB47ull;   // normal concurrent target (default 4)
            constexpr StringId64 kHoTgtA          = 0x4734285FD89016B2ull;   // buddy-priority surge target (default 7)
            constexpr StringId64 kHoTarget        = 0x666A36D5D105DD03ull;   // live target copied in defense-wave-active
            constexpr StringId64 kHoDmgStep       = 0xE08F5176DD52B65Bull;   // buddy HP lost per counted hit (6..13 by difficulty)

            constexpr StringId64 kSurvMgr         = SID("ss-survival-manager-1");
            constexpr StringId64 kSurvPrep        = SID("survival-preparation");
            constexpr StringId64 kSurvActive      = SID("survival-wave-active");
            constexpr StringId64 kSurvMaxAlive    = 0x4E653451F97CC60Full;   // real max-alive cap (6 normal / 4 small)
            constexpr StringId64 kSurvPerAlive    = 0x1CBBF65CE5371DD5ull;   // delay added per alive enemy (default 2)
            constexpr StringId64 kSurvDelay       = 0x256F0D15ED75453Dull;   // next-enemy base delay (s)
            constexpr StringId64 kSurvActiveDelay = 0xAB1B11590996DA64ull;   // active interval between spawns
            constexpr StringId64 kSurvCountdown   = 0x8E23FC1B281A6525ull;   // live 1-Hz countdown to next spawn
            constexpr StringId64 kSurvLeft        = 0x19B824F707FA6DD5ull;   // seconds left, = max time then -1/s after [6940]
            constexpr StringId64 kSurvMaxTime     = 0x26E6FE46943BBC7Eull;   // 'survival-max-time (90..180 s by intensity)

            constexpr StringId64 kSiegeMgr        = SID("ss-siege-manager-1");
            constexpr StringId64 kSiegePrep       = SID("siege-preparation");
            constexpr StringId64 kSiegeActive     = SID("siege-wave-active");
            constexpr StringId64 kSiegeActiveBool = SID("siege-wave-active?");
            constexpr StringId64 kSiegeTimer      = 0x63BC094B91169DCCull;
            constexpr StringId64 kSiegeReward     = 0xD142550841B0FC10ull;
            constexpr StringId64 kSiegeHud        = 0xF98195E7043901E2ull;
            constexpr StringId64 kSiegeHudEvt     = 0x615812BE75D0E1DDull;
            constexpr StringId64 kSiegeHudCount   = 0xA0B73E0F418F739Eull;
            constexpr StringId64 kSiegeHudPeak    = 0x9332CBD4CC7F5D3Eull;

            constexpr StringId64 kBossMgr         = SID("ss-boss-manager-1");
            constexpr StringId64 kSkullSpdEnt     = 0xF4D6F495976A7027ull;   // enemy-increased-speed (1.1x)
            constexpr StringId64 kSkullSpdVar     = 0x5858A1393B74B111ull;

            static_assert(kWm == SID("ss-wave-manager-1") && kStSetup == 0xAD21A3C93FA0E166ull
                && kStReady == 0x71FB977C898244FEull && kEvtSpawnNext == 0x4804433F930FB760ull
                && kAssaultMgr == 0x4360F62C7057591Dull && kHoMgr == 0xFA084D38FE77092Aull
                && kSurvMgr == 0xF07A029CDD71AF00ull && kSiegeMgr == 0x7BA5B53D5E75D495ull
                && kBossMgr == 0x0AC01FF2223E95EFull, "verified SIDs");

            static int  s_written = 0;
            static bool s_raised6 = false;
            static bool s_engagerOverridden = false, s_engagerDone = false;
            static bool s_assaultWaveSet = false, s_assaultPrepDone = false;
            static bool s_captureWaveSet = false;
            static int  s_captureExtraState = 0;          // 0=wait wave1, 1=sent wave2, 2=spawning, 3=done
            static int  s_captureOrigIdx = 0, s_captureAlive0 = 0;
            static float s_captureElapsed = 0;
            static uint8_t encounterLevel = 0;
            static int encounterTier = -1;                // native tier 0..5, read once per encounter
            static int s_engagerBase = 0;                 // the script's engager count before ours
            static int originalIntensity = 0;
            static uint64_t nextSpeedScan = 0;
            static bool addedWave = false;
            static uint64_t s_captureHudNext = 0;
            static int s_captureHudLast = -1;
            static bool s_holdoutDone = false;
            static bool s_huntedPrepDone = false, s_huntedActiveDone = false;
            static bool s_siegePrepDone = false;
            static std::unordered_set<StringId64> s_boostedNpcs;
            static coop::coopdiff::AssaultPick s_awPlan[coop::coopdiff::kAssaultMaxWaves] = {};
            static int  s_awK = 0, s_awWritten = 0;
            static bool s_awTried = false;

            const auto resetEncounter = [&]() {
                if (s_engagerOverridden) {
                    DC::Call<"npc-override-engager-count">(static_cast<int32_t>(-1));   // wm 'done never clears exe+3DA92E8
                    s_engagerOverridden = false;
                }
                s_written = 0; s_raised6 = false; s_engagerDone = false;
                s_assaultWaveSet = false; s_assaultPrepDone = false;
                s_captureWaveSet = false; s_captureExtraState = 0; s_captureOrigIdx = 0; s_captureAlive0 = 0; s_captureElapsed = 0; encounterLevel = 0; encounterTier = -1; s_engagerBase = 0; originalIntensity = 0; addedWave = false;
                s_holdoutDone = false; s_huntedPrepDone = false; s_huntedActiveDone = false; s_siegePrepDone = false;
                s_boostedNpcs.clear(); nextSpeedScan = 0;
                s_awK = 0; s_awWritten = 0; s_awTried = false;
            };

            // ASSAULT waves never shrink. Retail draws each wave's template at random from one intensity group
            // whose templates differ in size (b476: Capitol Hill i4 = 4,6,7,4 played 4/6/4). Once per encounter, after
            // 'select-wave-composition built the unused list and before wave 1: read the group table, predict retail's
            // own k draws (lookup-future does not consume; 'select-wave-npcs still draws once per wave), plan the order
            // (coopdiff::PlanAssault), write the unused list in play order and clear 'randomize. HARDER / HARDEST also take
            // templates of higher groups: wave w+1's group is written right after wave w's pick. Both PCs plan from the
            // same table, depth, level, tier and freshly seeded category -> same templates, same spawner names.
            const auto tickAssaultPlan = [&](int lvl, StringId64 st) {
                if (st == kStSetup) { s_awK = 0; s_awWritten = 0; s_awTried = false; return; }
                if (s_awWritten < s_awK && (st == kStRegions || st == kStPositions || st == kStRaycast || st == kStSpawnWave || st == kStAwareness)) {
                    const int done = static_cast<int32_t>(DC::Call<"darray-count">(DC::Call<"get-symbol">(kWmUsed, kWm)));
                    if (done == s_awWritten) {
                        DC::Call<"set-int32">(kWmIntensityIdx, static_cast<int32_t>(s_awPlan[done].group), kWm);
                        ++s_awWritten;
                    }
                    return;
                }
                if (s_awTried || !(st == kStSpawnCfg || st == kStCombat || st == kStFetchReg || st == kStFetchPos)
                    || !ENTITY::DOES_EXIST(kAssaultMgr)) return;
                s_awTried = true;
                namespace cd = coop::coopdiff;
                if (DC::Call<"darray-count">(DC::Call<"get-symbol">(kWmUsed, kWm)) != 0) return;   // a wave already picked
                cd::AssaultTable tab{};
                // size = entries that pass the spawn tags (planned 5/6/7, played 5/5/6), not the list length
                const int diffEn = static_cast<int32_t>(DC::Call<"get-difficulty-setting-enemies">());
                const bool invEn = ENTITY::DOES_EXIST(0xC526B3D9F59E70B6ull);   // invisible-enemies modifier entity (as enemysync.cpp)
                const uintptr_t groups = DC::Call<"get-symbol">(kWmGroups, kWm);
                const uintptr_t gdata = Rd<uintptr_t>(groups);
                bool ok = Rd<int32_t>(groups + 8) == 6;
                for (int g = 0; ok && g < 6; ++g) {
                    const uintptr_t e = gdata + 24 * g;   // {int intensity, templates {data, count}*, special*}
                    const uintptr_t list = Rd<uintptr_t>(e + 8);
                    tab.n[g] = Rd<int32_t>(list + 8);
                    ok = Rd<int32_t>(e) == g + 1 && tab.n[g] >= 1 && tab.n[g] <= cd::kAssaultMaxTemplates;
                    const uintptr_t data = Rd<uintptr_t>(list);
                    for (int i = 0; ok && i < tab.n[g]; ++i) {   // template {npcs, count}; npc entry {schema, tags*} 16 B, tags {int*, count}
                        const uintptr_t tpl = Rd<uintptr_t>(data + 8 * i), npcs = Rd<uintptr_t>(tpl);
                        const int nNpc = Rd<int32_t>(tpl + 8);
                        ok = nNpc >= 1 && nNpc <= 12;
                        for (int j = 0; ok && j < nNpc; ++j) {
                            const uintptr_t tg = Rd<uintptr_t>(npcs + 16 * j + 8);
                            int tags[8] = {}, nt = tg ? Rd<int32_t>(tg + 8) : 0;
                            ok = nt >= 0 && nt <= 8;
                            for (int q = 0; ok && q < nt; ++q) tags[q] = Rd<int32_t>(Rd<uintptr_t>(tg) + 4 * q);
                            tab.count[g][i] += ok && cd::WaveNpcSpawns(tags, nt, diffEn, invEn);
                        }
                    }
                }
                const uint64_t unused = DC::Call<"get-symbol">(kWmUnused, kWm);
                const int m = static_cast<int32_t>(DC::Call<"darray-count">(unused));
                int avail[cd::kAssaultMaxTemplates] = {};
                for (int i = 0; ok && i < m && i < cd::kAssaultMaxTemplates; ++i) {
                    const uintptr_t box = DC::Call<"darray-at">(unused, static_cast<uint64_t>(i));
                    avail[i] = Rd<uint8_t>(box + 12) == static_cast<uint8_t>(BoxedValueType::kI32) ? Rd<int32_t>(box) : -1;
                }
                unsigned rnd[cd::kAssaultMaxWaves] = {};
                for (int w = 0; w < cd::kAssaultMaxWaves; ++w)
                    rnd[w] = static_cast<unsigned>(DC::Call<"rogue-lookup-future-random-number-for-category">(kRngWaveComp, static_cast<uint64_t>(w + 1)));
                const int g0 = static_cast<int32_t>(DC::Call<"get-int32">(kWmIntensityIdx, kWm));
                const int more = cd::AssaultWaves(lvl, ENTITY::DOES_EXIST(kTlEnt));
                const int k = more > 0 ? more : static_cast<int32_t>(DC::Call<"get-int32">(kWmTotalWaves, kWm));
                const int b = lvl > 0 && originalIntensity >= 1 && originalIntensity <= 6 ? originalIntensity - 1 : g0;
                const auto native = g_coopNrDiff <= 5 && net::session::IsConnected()
                    ? static_cast<uint64_t>(g_coopNrDiff) : DC::Call<"get-difficulty">();
                const int tier = native <= 5 ? static_cast<int>(native) : 2;
                const bool mix = lvl > 0 && !DcTrue(DC::Call<"custom-run--is-dog-blacklisted?">());
                const int planned = ok ? cd::PlanAssault(tab, b, g0, avail, m, rnd, k, lvl, tier, mix, s_awPlan) : 0;
                if (!planned) {
                    TO1_LOG("[difficulty] ASSAULT plan skipped (table %s, %d unused, group %d, %d waves) - retail order\n", ok ? "ok" : "unreadable", m, g0, k);
                    return;
                }
                DC::Call<"darray-clear">(unused);
                for (int w = 0; w < planned; ++w)
                    DC::Call<"darray-append">(unused, DC::Call<"new-boxed-value">(static_cast<uint64_t>(BoxedValueType::kI32), s_awPlan[w].index), 0ull);
                DC::Call<"set-boolean">(kWmRandomize, 0ull, kWm);
                DC::Call<"set-int32">(kWmIntensityIdx, static_cast<int32_t>(s_awPlan[0].group), kWm);
                s_awK = planned; s_awWritten = 1;
                char line[96] = {}; int at = 0;
                for (int w = 0; w < planned && at < 80; ++w)
                    at += std::snprintf(line + at, sizeof line - at, "%s%d (i%d #%d)", w ? ", " : "", s_awPlan[w].count, s_awPlan[w].group + 1, s_awPlan[w].index);
                TO1_LOG("[difficulty] ASSAULT waves %s (%s, retail i%d, native %d%s)\n", line,
                    lvl == 0 ? "NORMAL order" : lvl == 1 ? "HARDER" : "HARDEST", b + 1, tier, mix || !lvl ? "" : ", dog blacklist");
            };

            if (!InNoReturn() || InNoReturnHub() || !ENTITY::DOES_EXIST(kWm)
                || (!net::session::IsConnected() && (coop::mpmenu::IsDailyRun() || !coop::mpmenu::InCoopFlow()))) {   // solo only for runs from the MULTIPLAYER menu (the native No Return stays retail)
                resetEncounter();
                return;
            }
            if (!encounterLevel) encounterLevel = coop::link::CoopDifficulty();
            const uint8_t level = encounterLevel;
            if (!level) {   // NORMAL keeps retail's templates, only plays them smallest first
                if (coop::coopdiff::kAssaultOrderNormal && ENTITY::DOES_EXIST(kAssaultMgr))
                    tickAssaultPlan(0, static_cast<StringId64>(DC::Call<"get-script-state">(kWm)));
                return;
            }
            // both PCs use the host's START difficulty (g_coopNrDiff, synced by the START message); solo its own.
            if (encounterTier < 0) {
                const auto native = g_coopNrDiff <= 5 && net::session::IsConnected()
                    ? static_cast<uint64_t>(g_coopNrDiff) : DC::Call<"get-difficulty">();
                encounterTier = coop::coopdiff::Tier(native <= 5 ? static_cast<int>(native) : 2);
            }
            const int tier = encounterTier;
            const bool isBoss = ENTITY::DOES_EXIST(kBossMgr);   // is-boss-encounter? is no DC symbol (always ~0)
            if (isBoss) { resetEncounter(); return; }
            const char* const lvlName = level == 1 ? "HARDER" : "HARDEST";
            const StringId64 wmState = static_cast<StringId64>(DC::Call<"get-script-state">(kWm));
            tickAssaultPlan(level, wmState);   // before step 1, which returns while in 'setup-encounter-intensity

            // 1. Encounter intensity raise (1-frame window in 'setup-encounter-intensity before 'select-wave-composition)
            if (wmState == kStSetup) {
                const int seen = static_cast<int32_t>(DC::Call<"get-int32">(kWmIntensity, kWm));
                if (seen >= 1 && seen <= 6 && seen != s_written) originalIntensity = seen;
                const int v = coop::coopdiff::ToWrite(seen, s_written, level, tier);   // tier
                if (!s_written) {
                    s_engagerDone = false; s_assaultWaveSet = false; s_assaultPrepDone = false;
                    s_captureWaveSet = false; s_captureExtraState = 0; s_holdoutDone = false;
                    s_huntedPrepDone = false; s_huntedActiveDone = false; s_siegePrepDone = false;
                    s_boostedNpcs.clear(); nextSpeedScan = 0;
                }
                s_raised6 = (v ? v : seen) == 6;
                if (!v) {
                    if (seen == 6 && !s_written) {
                        s_written = 6;
                        TO1_LOG("[difficulty] encounter intensity already 6 (the cap) - %s applies mode/AI overrides\n", lvlName);
                    }
                    return;
                }
                DC::Call<"set-int32">(kWmIntensity, v, kWm);
                s_written = v;
                if (net::session::IsConnected())
                    TO1_LOG("[difficulty] encounter intensity %d -> %d (%s, native %d, before the barrier)\n", seen, v, lvlName, tier);   // the epoch field always printed 0
                else
                    TO1_LOG("[difficulty] encounter intensity %d -> %d (%s, native %d, solo)\n", seen, v, lvlName, tier);
                return;
            }
            s_written = 0;

            if (addedWave && ENTITY::DOES_EXIST(kTlEnt)) {
                addedWave = false;
                DC::Call<"set-int32">(kWmTotalWaves, 3, kWm);
                if (ENTITY::DOES_EXIST(kAssaultMgr) &&
                    static_cast<int32_t>(DC::Call<"get-int32">(kAssaultRemWaves, kAssaultMgr)) == 4)
                    DC::Call<"set-int32">(kAssaultRemWaves, 3, kAssaultMgr);
            }

            // 2. Post-select-wave-composition / pre-ready-waiting: ASSAULT 4th wave & CAPTURE 2nd wave slot
            if (!isBoss && (wmState == kStSpawnCfg || wmState == kStCombat || wmState == kStFetchReg || wmState == kStFetchPos)) {
                if (!s_assaultWaveSet && ENTITY::DOES_EXIST(kAssaultMgr)) {
                    const bool hasTl = ENTITY::DOES_EXIST(kTlEnt);
                    const int want = coop::coopdiff::AssaultWaves(level, hasTl);
                    if (want > 0) {
                        DC::Call<"set-int32">(kWmTotalWaves, static_cast<int32_t>(want), kWm);
                        addedWave = true;
                        s_assaultWaveSet = true;
                        TO1_LOG("[difficulty] ASSAULT waves 3 -> %d (%s)\n", want, lvlName);
                    } else if (level >= 2 && hasTl) {
                        s_assaultWaveSet = true;   // log once: skipped for Time Limit
                        TO1_LOG("[difficulty] ASSAULT keeping 3 waves (%s, Time Limit active)\n", lvlName);
                    }
                }
                if (!s_captureWaveSet && ENTITY::DOES_EXIST(kSiegeMgr) && coop::coopdiff::CaptureExtraIntensityIdx(level) >= 0) {
                    DC::Call<"set-int32">(kWmTotalWaves, static_cast<int32_t>(2), kWm);
                    s_captureWaveSet = true;
                    TO1_LOG("[difficulty] CAPTURE wave slots 1 -> 2 (%s, extra defenders armed)\n", lvlName);
                }
            }

            // 3. Post-setup-combat-params: Engager budget past retail's cap of 3 (both script int & native override)
            if (!isBoss && !s_engagerDone && (wmState == kStFetchReg || wmState == kStFetchPos || wmState == kStReady)) {
                s_engagerDone = true;
                const uint64_t rawBase = DC::Call<"get-int32">(kWmEngagers, kWm);
                const int base = (rawBase != ~0ull) ? static_cast<int32_t>(rawBase) : 3;
                s_engagerBase = base;
                const int budget = coop::coopdiff::EngagerTarget(base, level, tier);   // tier
                const int tgt = ENTITY::DOES_EXIST(kHoMgr) ? coop::coopdiff::HoldoutEngagers(budget, level, base) : budget;
                if (tgt > 0) {
                    DC::Call<"set-int32">(kWmEngagers, static_cast<int32_t>(tgt), kWm);
                    if (!DcTrue(DC::Call<"get-boolean">(kWmStopEng, kWm))) {
                        DC::Call<"npc-override-engager-count">(static_cast<int32_t>(tgt));
                        s_engagerOverridden = true;
                    }
                    TO1_LOG("[difficulty] engager budget %d -> %d (%s)\n", base, tgt, lvlName);
                }
            }

            // 4. ASSAULT belt-and-suspenders in assault-preparation
            if (!isBoss && s_assaultWaveSet && !s_assaultPrepDone && ENTITY::DOES_EXIST(kAssaultMgr)
                && static_cast<StringId64>(DC::Call<"get-script-state">(kAssaultMgr)) == kAssaultPrep) {
                s_assaultPrepDone = true;
                const int want = coop::coopdiff::AssaultWaves(level, ENTITY::DOES_EXIST(kTlEnt));
                if (want > 0) {
                    const int rem = static_cast<int32_t>(DC::Call<"get-int32">(kAssaultRemWaves, kAssaultMgr));
                    if (rem == 3) DC::Call<"set-int32">(kAssaultRemWaves, static_cast<int32_t>(want), kAssaultMgr);
                }
            }

            // 5. HOLDOUT: bound quota and concurrent targets & scale buddy dmg-step once in defense-preparation (before the guest follows host spawns)
            if (!isBoss && !s_holdoutDone && ENTITY::DOES_EXIST(kHoMgr)
                && static_cast<StringId64>(DC::Call<"get-script-state">(kHoMgr)) == kHoPrep) {

                const int curTot   = static_cast<int32_t>(DC::Call<"get-int32">(kHoTotal, kHoMgr));
                const int curNorm  = static_cast<int32_t>(DC::Call<"get-int32">(kHoTgtB, kHoMgr));
                const int curSurge = static_cast<int32_t>(DC::Call<"get-int32">(kHoTgtA, kHoMgr));
                const int curDmg   = static_cast<int32_t>(DC::Call<"get-int32">(kHoDmgStep, kHoMgr));
                if (curTot <= 0 || curTot >= 200 || curNorm <= 0 || curNorm >= 20 || curSurge <= 0 || curSurge >= 20 || curDmg <= 0) return;
                s_holdoutDone = true;
                // retail buddy damage per hit (the old -20/-30% made HARDER/HARDEST easier on the buddy than NORMAL).
                // The quota came from the raised intensity; HoldoutScale starts from this stage's retail quota.
                const int raised = static_cast<int32_t>(DC::Call<"get-int32">(kWmIntensity, kWm));
                const auto t = coop::coopdiff::HoldoutScale(curTot, curNorm, curSurge, level, tier, raised, originalIntensity);
                DC::Call<"set-int32">(kHoTotal, t.total, kHoMgr);
                DC::Call<"set-int32">(kHoTgtB, t.norm, kHoMgr);
                DC::Call<"set-int32">(kHoTgtA, t.surge, kHoMgr);
                DC::Call<"set-int32">(kHoTarget, t.norm, kHoMgr);
                // The defense manager can appear after the initial engager write.
                if (s_engagerDone) {
                    const int cur = static_cast<int32_t>(DC::Call<"get-int32">(kWmEngagers, kWm));
                    const int capped = coop::coopdiff::HoldoutEngagers(cur, level, s_engagerBase);
                    if (cur > 0 && capped != cur) {
                        DC::Call<"set-int32">(kWmEngagers, static_cast<int32_t>(capped), kWm);
                        if (s_engagerOverridden) DC::Call<"npc-override-engager-count">(static_cast<int32_t>(capped));
                    }
                }
                TO1_LOG("[difficulty] HOLDOUT quota %d -> %d, alive %d/%d -> %d/%d, buddy dmg/hit %d (%s, native %d, intensity %d, original %d)\n",
                    curTot, t.total, curNorm, curSurge, t.norm, t.surge, curDmg, lvlName, tier, raised, originalIntensity);
            }

            // 6. HUNTED: raise max-alive & lower per-alive delay in survival-preparation; base delay + I6 fill on wave-active entry
            if (!isBoss && ENTITY::DOES_EXIST(kSurvMgr)) {
                const StringId64 st = static_cast<StringId64>(DC::Call<"get-script-state">(kSurvMgr));
                if (!s_huntedPrepDone && st == kSurvPrep) {

                    const int curMax = static_cast<int32_t>(DC::Call<"get-int32">(kSurvMaxAlive, kSurvMgr));
                    const int curPer = static_cast<int32_t>(DC::Call<"get-int32">(kSurvPerAlive, kSurvMgr));
                    if (curMax <= 0 || curPer <= 0) return;
                    s_huntedPrepDone = true;
                    const int newMax = coop::coopdiff::HuntedMaxAlive(curMax, level, tier);   // tier
                    const int newPer = coop::coopdiff::HuntedPerAliveDelay(curPer, level);
                    if (newMax != curMax && newMax > 0 && newMax < 20) DC::Call<"set-int32">(kSurvMaxAlive, static_cast<int32_t>(newMax), kSurvMgr);
                    if (newPer != curPer && newPer >= 1 && newPer < 10) DC::Call<"set-int32">(kSurvPerAlive, static_cast<int32_t>(newPer), kSurvMgr);
                    TO1_LOG("[difficulty] HUNTED max alive %d -> %d, per-alive delay %d -> %d s (%s)\n",
                        curMax, newMax, curPer, newPer, lvlName);
                } else if (!s_huntedActiveDone && st == kSurvActive) {
                    // [6D08]/[6940] adjust the delay only after the first wave request; [4B58] then counts
                    // kSurvLeft down from the max time in the same frame. Earlier reads saw the declared 6 s.
                    const int left = static_cast<int32_t>(DC::Call<"get-int32">(kSurvLeft, kSurvMgr));
                    const int full = static_cast<int32_t>(DC::Call<"get-int32">(kSurvMaxTime, kSurvMgr));
                    const int d = static_cast<int32_t>(DC::Call<"get-int32">(kSurvDelay, kSurvMgr));
                    if (d > 0 && left > 0 && left < full && full <= 600) {
                        s_huntedActiveDone = true;
                        const bool infected = DcTrue(DC::Call<"get-boolean">(kWmFactionOn, kWm))
                            && static_cast<int32_t>(DC::Call<"get-int32">(kWmFaction, kWm)) == 3;
                        const int nd = coop::coopdiff::HuntedBaseDelay(d, s_raised6, level, tier, originalIntensity, infected);
                        if (nd > 0 && nd < 60 && nd != d) {
                            DC::Call<"set-int32">(kSurvDelay, static_cast<int32_t>(nd), kSurvMgr);
                            DC::Call<"set-int32">(kSurvActiveDelay, static_cast<int32_t>(nd), kSurvMgr);
                            const int cd = static_cast<int32_t>(DC::Call<"get-int32">(kSurvCountdown, kSurvMgr));
                            if (cd > nd && cd < 60) DC::Call<"set-int32">(kSurvCountdown, static_cast<int32_t>(nd), kSurvMgr);
                        }
                        TO1_LOG("[difficulty] HUNTED base delay %d -> %d s (%s, native %d, original %d%s%s)\n", d, nd, lvlName, tier,
                            originalIntensity, infected ? ", infected" : "", s_raised6 ? ", +I6 fill" : "");
                    }
                }
            }

            // 7. CAPTURE / SIEGE: intensity-6 safe fill in siege-preparation + extra defenders on siege-wave-active start
            if (!isBoss && ENTITY::DOES_EXIST(kSiegeMgr)) {
                const StringId64 st = static_cast<StringId64>(DC::Call<"get-script-state">(kSiegeMgr));
                if (!s_siegePrepDone && st == kSiegePrep) {
                    s_siegePrepDone = true;
                    if (s_raised6) {
                        const int t = static_cast<int32_t>(DC::Call<"get-int32">(kSiegeTimer, kSiegeMgr));
                        const int c = static_cast<int32_t>(DC::Call<"get-int32">(kSiegeReward, kSiegeMgr));
                        DC::Call<"set-int32">(kSiegeTimer, static_cast<int32_t>(120), kSiegeMgr);
                        DC::Call<"set-int32">(kSiegeReward, static_cast<int32_t>(8), kSiegeMgr);
                        TO1_LOG("[difficulty] SIEGE intensity 6: safe timer %d -> 120 s, safe reward %d -> 8\n", t, c);
                    }
                } else if (s_captureWaveSet && st == kSiegeActive) {
                    if (g_barrierFrozen || TIME::IS_GAME_PAUSED() || !(dt > 0.f) || !std::isfinite(dt)) return;
                    if (s_captureExtraState == 1 || s_captureExtraState == 2) s_captureElapsed += dt;
                    if (s_captureExtraState == 0 && wmState == kStReady
                        && DcTrue(DC::Call<"get-boolean">(kSiegeActiveBool, kSiegeMgr))) {
                        const uint64_t rawIdx = DC::Call<"get-int32">(kWmIntensityIdx, kWm);
                        const uint64_t rawAlive = DC::Call<"npc-group-alive-count">(kWmWaveNpcs);
                        s_captureOrigIdx = (rawIdx != ~0ull) ? static_cast<int32_t>(rawIdx) : 0;
                        s_captureAlive0 = (rawAlive != ~0ull) ? static_cast<int32_t>(rawAlive) : 0;
                        if (rawIdx > 5 || rawAlive > 99) return;
                        // the extra defenders only within the alive cap (both PCs see the same seeded wave 1).
                        const int extraIdx = coop::coopdiff::CaptureExtraFor(level, tier, s_captureAlive0);
                        if (extraIdx < 0) {
                            DC::Call<"set-int32">(kWmTotalWaves, static_cast<int32_t>(1), kWm);   // undo step 2's slot
                            s_captureExtraState = 3;
                            s_captureHudNext = 0;
                            s_captureHudLast = -1;
                            TO1_LOG("[difficulty] CAPTURE no extra defenders (%s, %d alive, cap %d)\n",
                                lvlName, s_captureAlive0, coop::coopdiff::AliveCap(level, tier));
                            return;
                        }
                        s_captureElapsed = 0;
                        DC::Call<"set-int32">(kWmIntensityIdx, static_cast<int32_t>(extraIdx), kWm);
                        DC::Call<"send-event">(kEvtSpawnNext, kWm);
                        s_captureExtraState = 1;
                        TO1_LOG("[difficulty] CAPTURE spawning extra defenders (+%d, %s, before=%d)\n",
                            extraIdx == 0 ? 4 : 5, lvlName, s_captureAlive0);
                    } else if (s_captureExtraState == 1) {
                        const uint64_t rawAlive = DC::Call<"npc-group-alive-count">(kWmWaveNpcs);
                        const int alive = (rawAlive != ~0ull) ? static_cast<int32_t>(rawAlive) : s_captureAlive0;
                        if (wmState != kStReady || alive > s_captureAlive0 || s_captureElapsed > 2.0f)
                            s_captureExtraState = 2;
                    } else if (s_captureExtraState == 2) {
                        if (wmState == kStReady || wmState == kStDone || s_captureElapsed > 4.0f) {
                            DC::Call<"set-int32">(kWmIntensityIdx, static_cast<int32_t>(s_captureOrigIdx), kWm);
                            s_captureExtraState = 3;
                            s_captureHudNext = 0;
                            s_captureHudLast = -1;
                        }
                    }
                    // ss-siege-manager and its completion check use this wave group, excluding
                    // chained infected and other level props. Check both PCs after late spawns,
                    // widget creation, native death callbacks and the numeric-to-pip transition.
                    if (s_captureExtraState == 3 && GetTickCount64() >= s_captureHudNext) {
                        const uint64_t now = GetTickCount64();
                        s_captureHudNext = now + 150;
                        const uint64_t raw = DC::Call<"npc-group-alive-count">(kWmWaveNpcs);
                        if (raw <= 99 && DcTrue(DC::Call<"gui2-widget-exists?">(kSiegeHud))) {
                            const int alive = static_cast<int>(raw);
                            const int shown = static_cast<int32_t>(DC::Call<"get-int32">(kSiegeHudCount, kSiegeHud));
                            const int peak = static_cast<int32_t>(DC::Call<"get-int32">(kSiegeHudPeak, kSiegeHud));
                            const auto plan = coop::coopdiff::PlanCaptureHud(alive, shown, peak, s_captureHudLast);
                            if (alive != s_captureHudLast || plan.invalidate)
                                TO1_LOG("[difficulty] CAPTURE defenders=%d HUD cached=%d peak=%d reset=%d (%s)\n",
                                    alive, shown, peak, plan.resetPeak, lvlName);
                            if (plan.send) {
                                const auto count = DC::Call<"new-boxed-value">(static_cast<uint64_t>(BoxedValueType::kI32), alive);
                                const auto reset = DC::Call<"new-boxed-value">(static_cast<uint64_t>(BoxedValueType::kBool), plan.resetPeak ? 1ull : 0ull);
                                if (DcTrue(count) && DcTrue(reset)) {
                                    // A same-count event updates the peak but skips the redraw.
                                    if (plan.invalidate) DC::Call<"set-int32">(kSiegeHudCount, -1, kSiegeHud);
                                    DC::Call<"send-event">(kSiegeHudEvt, kSiegeHud, count, reset);
                                    if (alive == s_captureHudLast) s_captureHudNext = now + 750;
                                }
                            }
                            s_captureHudLast = alive;
                        }
                    }
                }
            }

            // Only wave copies get a speed override. Retail owns current/max HP, including card modifiers.
            if (!isBoss && level == 2) {
                // Reading the enemy array costs one native call per entry. Only
                // first sightings require a speed write. Leave combat sync at full rate.
                const auto now = GetTickCount64();
                if (now < nextSpeedScan) return;
                nextSpeedScan = now + 50;
                const bool hasSpdSkull = ENTITY::DOES_EXIST(kSkullSpdEnt);
                float skullSpd = 1.1f;
                if (hasSpdSkull) {
                    const uint64_t rawSpd = DC::Call<"get-float">(kSkullSpdVar, kSkullSpdEnt);
                    if (rawSpd != ~0ull) skullSpd = floatFromUint64(rawSpd);
                }
                const float spdScale = coop::coopdiff::EnemySpeedScale(level, hasSpdSkull, skullSpd);

                for (StringId64 npc : FEDRA::GET_ALL_ENEMIES()) {
                    if (!npc || npc == ~0ull || s_boostedNpcs.count(npc) || coop::enemies::IsPuppet(npc) || !ENTITY::DOES_EXIST(npc)) continue;
                    // A failed native lookup is not a permanent classification.
                    const auto dead = DC::Call<"character-is-dead?">(npc);
                    if (dead == ~0ull) continue;
                    if (dead) { s_boostedNpcs.insert(npc); continue; }
                    const auto spawner = DC::Call<"get-spawner">(npc);
                    if (spawner == ~0ull) continue;
                    s_boostedNpcs.insert(npc);
                    // Named level spawners include Capitol Hill's chained infected, outside the wave roster.
                    if (!coop::coopdiff::WaveSpeedEligible(level, isBoss, spawner != 0)) continue;
                    if (spdScale > 1.0f) {
                        DC::Call<"npc-set-movement-speed-scale">(npc, spdScale);
                    }
                }
            }
        }

        // One of us lost this run and it still goes on here: he died in the encounter we had just won (its script doesn't hear 'player-died any more), we
        // died after our own win, or his message got lost. It ends in this fight, or as soon as we stand in the Hideout, the way the game itself leaves it
        // after a failed run: both managers wait for 'post-flow-complete, then come the save, the menu, a new run.
        void TickRunLost()
        {
            static float s_next = 0.0f, s_fine = 0.0f;
            static uint32_t s_ours = 0;                   // the run we reported ourselves
            const bool live = RunIsCoop() && InNoReturn() && ENTITY::DOES_EXIST(SID("player")), gameOver = live && !InNoReturnHub() && RunOver();
            // until the screen is black: a real death now would count the run twice ('player-died again)
            if (gameOver && !DcTrue(DC::Call<"player-already-dead?">())) DC::Call<"set-player-invincible">();
            if (g_clock < s_next) return;
            s_next = g_clock + 0.5f;
            const uint32_t seed = RunSeed();
            if (gameOver) coop::link::SetRunOver(s_ours = seed);
            // alone in the lobby our own death after a win costs nothing, as in the game itself; he may still come back and hear of it
            if (!live || !RunGoesOn() || !coop::link::RunIsOver(seed) || (!coop::lobby::PartnerId() && coop::link::PeerRunOver() != seed)) { s_fine = g_clock; return; }
            using coop::nrdeath::LostStep;
            constexpr StringId64 kEm = SID("ss-encounter-manager-1"), kHub = SID("ss-hub-manager-1"), kFlow = SID("ss-post-encounter-flow-1"), kScore = SID("ss-score-manager-1");
            const auto state = [](StringId64 script) { return ENTITY::DOES_EXIST(script) ? static_cast<StringId64>(DC::Call<"get-script-state">(script)) : 0; };
            const bool here = FramePlayerExists() && !g_barrierFrozen && !TIME::IS_GAME_PAUSED() && !DcTrue(DC::Call<"player-already-dead?">());
            const StringId64 em = state(kEm);
            bool hubIdle = here && InNoReturnHub() && em == SID("respite") && state(kFlow) == SID("wait-for-encounter-event") && !DcTrue(DC::Call<"fact-bool">(SID("player"), SID("in-workbench"), 0ull));
            const StringId64 hub = hubIdle ? state(kHub) : 0;
            const bool his = s_ours != seed;              // else his run only followed ours
            const char* who = his ? "the partner" : "us";
            for (const StringId64 busy : { StringId64(0), SID("initial"), SID("map-table-enter"), SID("map-table-idle"), StringId64(0x42688F65819DFF93ull) }) hubIdle &= hub != busy;   // not 'map-table-exit: it stays that after a look at the board
            // 2 s: the message of his death ends it sooner and brings his result
            const bool stillTrying = g_nrDiedPending || g_killRetry.remaining || g_clock - s_fine < 2.0f;
            switch (coop::nrdeath::LostRun(stillTrying, here && !gameOver && !InNoReturnHub() && em == SID("encounter"), hubIdle)) {
            case LostStep::Wait: return;
            case LostStep::FailHere:
                TO1_LOG("[death] this run is over for %s - ours ends in this encounter\n", who);
                g_nrHostDeath.MarkApplied(coop::enemies::EncounterEpoch());   // nobody died here: he isn't told so
                g_failHereAt = g_clock;
                DC::Call<"broadcast-event">(SID("player-died"));
                break;
            case LostStep::LeaveHub:
                DC::Call<"broadcast-event">(0x3840C8B62830E64Eull);              // ss-game-over sends it: nine one-run trials start again at 0
                DC::Call<"set-boolean">(0x66EB4B0B2813C7EFull, 1ull, kHub);      // as after a failed run; without it the script makes the ended run active again until the menu is there
                DC::Call<"set-boolean">(SID("encounter-success"), 0ull, kEm);    // the script asks this whether the run was won
                DC::Call<"force-state-change">(kScore, SID("wait-for-post-flow-run-complete"));   // it saves the high score there
                DC::Call<"force-state-change">(kEm, SID("wait-for-post-flow-run-complete"));
                DC::Call<"rogue-set-run-active">(0ull);
                DC::Call<"broadcast-event">(SID("post-flow-complete"));
                TO1_LOG("[death] this run is over for %s - ours ends in the Hideout (encounter manager now %016llX)%s\n", who, static_cast<unsigned long long>(state(kEm)),
                    RunGoesOn() ? " WARNING: it still goes on, trying again" : "");
                break;
            }
            Flash(his ? "Your partner's run is over - it ends for both of you" : "The run is over - it ends for both of you");
        }

        void TickNoReturnDeath()
        {
            TickRunLost();
            const uint32_t epoch = coop::enemies::EncounterEpoch();
            if (!net::session::IsConnected() || epoch == 0) {     // session or partner reset
                g_nrHostDeath.Reset();
                g_killRetry = {};
                g_nrDiedPending = g_nrDiedApplied = g_nrOutsideLogged = 0;
                return;
            }
            const char* role = net::session::IsHost() ? "host" : "client";
            if (!g_nrDiedPending) {
                if (g_nrDiedApplied == epoch) {
                    if (RunOver()) {
                        if (g_killRetry.remaining) TO1_LOG("[death] the run is over here too\n");
                        g_killRetry = {};
                    }
                    else if (g_killRetry.remaining && !g_barrierFrozen && !TIME::IS_GAME_PAUSED() && InNoReturn()
                        && !InNoReturnHub() && ENTITY::DOES_EXIST(SID("player"))) {
                        const bool dead = DcTrue(DC::Call<"player-already-dead?">());
                        const bool playable = !dead && DcTrue(DC::Call<"rogue-player-in-encounter?">())
                            && DcManager::LookupObject(SID("player"));
                        if (g_killRetry.Poll(playable, dead)) {
                            TO1_LOG("[death] the run goes on here: our player dies too\n");
                            DC::Call<"kill-player">();
                        }
                    }
                    return;
                }
                const bool live = InNoReturn() && ENTITY::DOES_EXIST(SID("player"));
                const bool inEnc = live && DcTrue(DC::Call<"rogue-player-in-encounter?">());
                const bool buddyDead = live && coop::enemies::HoldoutBuddyDead();   // a killed HOLDOUT buddy fails this run too
                const bool gameOver = live && RunOver();
                const bool dead = live && (buddyDead || gameOver || DcTrue(DC::Call<"player-already-dead?">()));   // ss-game-over
                if (g_nrHostDeath.Update(coop::nrdeath::Active(InNoReturnHub(), inEnc, buddyDead, gameOver), epoch, dead)) {
                    const uint8_t why = gameOver && RunAbandoned() ? 1 : buddyDead && !DcTrue(DC::Call<"player-already-dead?">()) ? 2 : 0;
                    net::session::SendEvent(NEVT_COOP_HOST_DIED, CoopHostDiedEvent{ epoch, why });
                    TO1_LOG("[death] our %s %s (encounter %u) - the partner is told\n", role, why == 1 ? "abandoned the run" : why == 2 ? "lost the companion" : "died", epoch);
                } else if (dead && !inEnc && g_nrOutsideLogged != epoch) {
                    g_nrOutsideLogged = epoch;
                    TO1_LOG("[death] our %s is dead outside an encounter (%u) - the partner is not told\n", role, epoch);
                }
                return;
            }
            coop::nrdeath::ClientView v;
            v.inNoReturn = InNoReturn();
            v.playerExists = ENTITY::DOES_EXIST(SID("player"));
            v.playerObject = v.playerExists && DcManager::LookupObject(SID("player")) != 0;
            const bool ask = v.inNoReturn && v.playerExists && v.playerObject;   // natives only with a player
            // our encounter is won already (up to 3 s apart): the event ends nothing any more, it only puts the failed screen over the win (TickRunLost ends the run later)
            constexpr StringId64 kEmMgr = SID("ss-encounter-manager-1");
            v.inEncounter = ask && DcTrue(DC::Call<"rogue-player-in-encounter?">()) && (RunOver() || !ENTITY::DOES_EXIST(kEmMgr)
                || static_cast<StringId64>(DC::Call<"get-script-state">(kEmMgr)) == SID("encounter"));
            v.alreadyDead = ask && (DcTrue(DC::Call<"player-already-dead?">()) || downed::SelfState() == downed::State::Dead);   // bled out: kill-player is on its way
            const coop::nrdeath::Verdict verdict = coop::nrdeath::ClientCheck(g_nrDiedPending, epoch, g_nrDiedApplied, v);
            if (verdict == coop::nrdeath::Verdict::Kill && g_clock - g_nrDiedAt < 0.5f) {   // his result comes a moment after this message: our script must score with it
                std::lock_guard lock(g_scoreMx);           // not held while 'player-died goes out: the script scores in there
                if (g_score.haveTheirs && !g_score.haveResult && !g_score.scored) return;
            }
            if (verdict == coop::nrdeath::Verdict::Kill) {
                g_nrDiedApplied = g_nrDiedPending;
                g_killRetry.Arm();
                g_nrDiedPending = 0;
                g_nrHostDeath.MarkApplied(g_nrDiedApplied);      // first: never echo it back
                // what the engine itself broadcasts when a player dies (exe+B573D9, the same list): every script reacts as to a real death --
                // run failed, the attempt counted, the timer gone. Not while a run is over already (abandoned): g_killRetry sees that.
                if (!RunOver()) DC::Call<"broadcast-event">(SID("player-died"));
                TO1_LOG("[death] the partner %s (encounter %u) - the run ends here too\n", g_nrDiedWhy == 1 ? "abandoned the run" : g_nrDiedWhy == 2 ? "lost the companion" : "died", g_nrDiedApplied);
                Flash(g_nrDiedWhy == 1 ? "Your partner abandoned the run - it ends for both of you" : g_nrDiedWhy == 2 ? "The companion you defended died - the run ends for both of you" : "Your partner died - the run ends for both of you");
            } else if (!coop::nrdeath::Transient(verdict) || g_clock - g_nrDiedAt > coop::nrdeath::kClientRetrySeconds) {
                TO1_LOG("[death] the partner died (encounter %u) - not applied here (%s): %s\n", g_nrDiedPending, role, coop::nrdeath::VerdictName(verdict));
                g_nrDiedPending = 0;
            }
        }
    }

    bool RunEnds() { return RunOver() || RunEnding(); }

    void OnHostDied(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        if (!coop::nrdeath::AcceptPeerDeathSender(net::session::IsHost(), senderSlot) || size < sizeof(CoopHostDiedEvent)) return;
        CoopHostDiedEvent e;
        memcpy(&e, data, sizeof(e));
        const uint32_t epoch = coop::enemies::EncounterEpoch();
        if (e.encEpoch == 0 || e.encEpoch != epoch) {   // in another place of the same run: TickRunLost
            TO1_LOG("[death] the partner died in encounter %u - ignored, ours is %u\n", e.encEpoch, epoch);
            return;
        }
        if (g_nrDiedApplied == e.encEpoch || g_nrDiedPending == e.encEpoch) return;
        g_nrDiedWhy = e.abandoned;
        g_nrDiedPending = e.encEpoch;                         // applied on the game thread, TickNoReturnDeath
        g_nrDiedAt = g_clock;
    }

    // ------------------------------------------------------------------ placed items (trap mines)
    // A trap mine is not thrown through the throw hook: the game spawns it as a projectile of the
    // held item. Every projectile our character spawns is logged by item; a trap / mine one is
    // followed until it stops moving, then its spot goes to the partner as a "throw" from just
    // above it, so their game drops the same item there.
    namespace {
        struct Placed { uint64_t item; uintptr_t proc; float born; float lastMove; float pos[3]; bool have; bool sent; };
        std::vector<Placed> g_placed;
        std::mutex g_placedLock;
        std::vector<Placed> g_placedIn;   // from the spawn hook (any thread)

        const char* PlacedName(uint64_t sid)
        {
            const char* n = (sid && NdGameSdk::Sidbase::g_bSidbaseAvailable) ? NdGameSdk::Sidbase::StringIdToStringInternal(static_cast<StringId64>(sid)) : nullptr;
            return (n && n[0]) ? n : "?";
        }
        bool IsTrapItem(uint64_t sid)
        {
            const char* n = PlacedName(sid);
            return std::strstr(n, "trap") || std::strstr(n, "mine") || std::strstr(n, "tripwire");
        }
        bool ReadProcPos(uintptr_t proc, float* out)
        {
            if (!SafeRW(proc + 0x130, out, 3 * sizeof(float), false)) return false;   // object locator (as on characters)
            return std::isfinite(out[0]) && std::isfinite(out[1]) && std::isfinite(out[2]) &&
                std::fabs(out[0]) < 1.0e5f && std::fabs(out[1]) < 1.0e5f && std::fabs(out[2]) < 1.0e5f;
        }

        void TickPlacedItems()
        {
            {
                std::lock_guard<std::mutex> lk(g_placedLock);
                for (Placed& p : g_placedIn) { p.born = p.lastMove = g_clock; g_placed.push_back(p); }
                g_placedIn.clear();
            }
            for (size_t i = 0; i < g_placed.size();) {
                Placed& p = g_placed[i];
                const bool trap = IsTrapItem(p.item);
                float now[3];
                const bool ok = ReadProcPos(p.proc, now);
                if (ok) {
                    if (!p.have) {
                        p.have = true;
                    }
                    else {
                        const float dx = now[0] - p.pos[0], dy = now[1] - p.pos[1], dz = now[2] - p.pos[2];
                        if (dx * dx + dy * dy + dz * dz > 0.0004f) p.lastMove = g_clock;
                    }
                    memcpy(p.pos, now, sizeof p.pos);
                }
                const float age = g_clock - p.born;
                const bool settled = p.have && age > 0.4f && g_clock - p.lastMove > 0.5f;
                if (trap && !p.sent && (settled || (p.have && age > 6.0f))) {
                    p.sent = true;
                    TO1_LOG("[placed] %s settled at %.2f %.2f %.2f%s\n", PlacedName(p.item), p.pos[0], p.pos[1], p.pos[2],
                        net::session::IsRunning() ? " -> sent to the partner" : " (no session)");
                    if (net::session::IsRunning()) {
                        ProjectileThrowEvent evt{};
                        evt.fromPos[0] = p.pos[0]; evt.fromPos[1] = p.pos[1] + 0.35f; evt.fromPos[2] = p.pos[2];
                        evt.toPos[0] = p.pos[0];   evt.toPos[1] = p.pos[1];          evt.toPos[2] = p.pos[2];
                        evt.throwableSID = p.item;
                        net::session::SendEvent(NEVT_THROWPROJECTILE, evt);
                    }
                }
                if (p.sent || !trap || age > 8.0f || (!ok && age > 1.0f)) { g_placed.erase(g_placed.begin() + i); continue; }
                ++i;
            }
        }
    }

    // ------------------------------------------------------------------ noisemaker-map card modifier
    // ss-modifier-noisemaker-map throws an ownerless 'bottle near its OWN player on a random timer (stealth only) and posts a
    // 'distraction there: the partner never saw / heard it and the enemies the partner's PC runs never reacted. The bottle is
    // captured in the EmitThrownProjectile hook (NoteOwnerlessBottle) and sent here, only while the modifier entity exists.
    namespace {
        constexpr StringId64 kNoisemakerEntity = 0xCBFFF3CADE9C5E19ull;   // ss-modifiers-manager: entity-exists? of noisemaker-map
        std::mutex g_nmLock;
        std::vector<CoopNoisemakerEvent> g_nmIn;   // from the hook (any thread)

        void TickNoisemaker()
        {
            std::vector<CoopNoisemakerEvent> q;
            {
                std::lock_guard<std::mutex> lk(g_nmLock);
                q.swap(g_nmIn);
            }
            const uint32_t epoch = coop::enemies::EncounterEpoch();
            if (q.empty() || !net::session::IsConnected() || !epoch || !InNoReturn() || InNoReturnHub() || !ENTITY::DOES_EXIST(kNoisemakerEntity)) return;
            for (CoopNoisemakerEvent& e : q) {
                e.encEpoch = epoch;
                if (!CoopNoisemakerOk(e)) continue;
                net::session::SendEvent(NEVT_COOP_NOISEMAKER, e);
                static int s_logs = 0;
                if (++s_logs <= 400) TO1_LOG("[noisemaker] our bottle at %.1f %.1f %.1f -> sent to the partner\n", e.to[0], e.to[1], e.to[2]);
            }
        }
    }

    // ------------------------------------------------------------------ start beside the host
    // Every No Return mode manager picks the player start with group-random 4FC62CD876345934 = darray-at(list,
    // random-integer(n, 0, 0)) -- the GLOBAL unseeded generator -- over its 'rogue-player-spawner list, keeps it in its
    // symbol F58E5C89DCE15BD9 and puts 'player there (lambda F745DF631A54EF30 = stop-animating + send-event 'teleport-player
    // <spawner locator>; ss-assault-manager setup blocks [3D90] / [4788]): the two players started at different spots. The host
    // sends its pick (NEVT_COOP_STARTSPOT, on the pick + every 2 s for 30 s); the client, once its own manager has placed it,
    // takes the host's spawner as its own (the manager's later camera look-at [34F8] / spawn tag [4050] read that symbol) and
    // moves only if the encounter starts differ. Never displace a player in the Hideout.
    namespace {
        constexpr StringId64 kStartSpawnVar = 0xF58E5C89DCE15BD9ull;   // mode manager symbol: its picked 'rogue-player-spawner
        constexpr StringId64 kNullSpawner = SID("null");             // 5B9BC4BA528108E4, the symbol's value before the pick
        constexpr StringId64 kStartMgrs[] = {
            0x4360F62C7057591Dull,   // ss-assault-manager-1
            0x7BA5B53D5E75D495ull,   // ss-siege-manager-1 (CAPTURE)
            0xF07A029CDD71AF00ull,   // ss-survival-manager-1 (HUNTED)
            0xFA084D38FE77092Aull,   // ss-defense-manager-1 (HOLDOUT)
            0xE34A60098AFA61DDull,   // ss-hard-assault-manager-1 (Brewery)
        };
        constexpr uint64_t kStartWindowMs = 30000;     // after our manager's pick; later = the encounter is under way
        constexpr uint64_t kStartSettleMs = 150;       // after our own placement; < the manager's wait(0.25) before its camera look-at [34F8]
        constexpr float    kStartPlacedDist = 3.0f;    // we stand on our own pick = placed and not walked off yet
        struct StartSpot { uint32_t epoch = 0; bool done = false; StringId64 sent = 0; uint64_t firstMs = 0, placedMs = 0, sentMs = 0; };
        StartSpot g_spot;
        CoopStartSpotEvent g_spotRx{};                 // the host's newest pick (client)
        bool g_spotInHub = false;

        StringId64 StartManager()
        {
            for (StringId64 m : kStartMgrs) if (ENTITY::DOES_EXIST(m)) return m;
            return 0;
        }

        bool SpawnerFrame(StringId64 spawner, Vector3& p, Quaternion& q)
        {
            if (!DC::BoolResult(DC::Call<"get-spawner">(spawner))) return false;   // get-spawner-locator answers 0,0,0 for a missing one
            const uintptr_t loc = LOCATOR::GET_SPAWNER_LOCATOR(spawner);
            if (!loc || loc == ~uintptr_t(0)) return false;
            const uintptr_t pp = DC::Call<"get-locator-position">(loc);
            const uintptr_t qq = DC::Call<"get-locator-rotation">(loc);
            if (!San(pp) || !San(qq)) return false;   // guard ~0ull / bad ptr
            p = Rd<Vector3>(pp);
            q = Rd<Quaternion>(qq);
            return std::isfinite(p.x) && std::isfinite(p.y) && std::isfinite(p.z);
        }

        // 0.9 m beside 'at' (right / left / behind / in front of q): keep the native start if no candidate passes
        bool BesideSpot(const Vector3& at, const Quaternion& q, Vector3& out, int& which)
        {
            const float qa[4] = { q.x, q.y, q.z, q.w };
            for (int i = 0; i < coop::kStartSpotCandidates; ++i) {
                float off[3];
                if (!coop::StartSpotOffset(qa, i, off)) continue;
                const Vector3 c(at.x + off[0], at.y + off[1], at.z + off[2]);
                const auto pos = MEMORY::ALLOC_VECTOR(c);
                if (!pos || pos == ~0ull) return false;
                const uint64_t r = DC::Call<"is-point-on-nav-mesh?">(pos, 0.3f, 1.0f, SID("player"));
                if (r != ~0ull && (r & 1)) { out = c; which = i; return true; }
            }
            return false;
        }

        void TickStartSpot()
        {
            const uint64_t now = GetTickCount64();
            if (!net::session::IsConnected() || !InNoReturn() || !FramePlayerExists()) {   // cached per coop tick
                if (!net::session::IsConnected()) g_spotRx = CoopStartSpotEvent{};   // a new session numbers its epochs from 1 again
                g_spot = StartSpot{};
                g_spotInHub = false;
                return;
            }
            TaskId task{};
            if (!CurrentTask(task)) return;
            const bool hub = task.node == SID("t2r-hub-proto");
            if (hub && !g_spotInHub) {
                g_spotRx = {};
                g_spot = {};
            }
            g_spotInHub = hub;
            const uint32_t epoch = coop::enemies::EncounterEpoch();
            if (!coop::StartSpotEncounter(hub, epoch)) return;
            if (epoch != g_spot.epoch) { g_spot = StartSpot{}; g_spot.epoch = epoch; }
            if (g_spot.done) return;
            const StringId64 mgr = StartManager();
            const uint64_t pick = mgr ? DC::Call<"get-symbol">(kStartSpawnVar, mgr) : 0;
            if (!pick || pick == ~0ull) return;                // not picked yet (a missing native answers ~0)
            if (pick == kNullSpawner) return;                  // 'null until the manager picks; sent as the host's start it made the client stay put
            if (!g_spot.firstMs || g_barrier.freezeActive) g_spot.firstMs = now;   // the wait at the start line does not count
            const bool late = now - g_spot.firstMs > kStartWindowMs;
            if (net::session::IsHost()) {
                if (late) { g_spot.done = true; return; }
                if (pick != g_spot.sent || now - g_spot.sentMs >= 2000) {   // resent: a partner that connects a little late still follows
                    const CoopStartSpotEvent e{ epoch, pick, mgr };
                    net::session::SendEvent(NEVT_COOP_STARTSPOT, e);
                    if (pick != g_spot.sent)
                        TO1_LOG("[start-spot] our start in encounter %u is %016llX - the partner is told\n", epoch, static_cast<unsigned long long>(pick));
                    g_spot.sent = pick;
                    g_spot.sentMs = now;
                }
                return;
            }
            if (late) {
                g_spot.done = true;
                TO1_LOG("[start-spot] no start from the host for encounter %u (last: %u) - we stay\n", epoch, g_spotRx.encEpoch);
                return;
            }
            Vector3 own;
            Quaternion ownQ;
            if (!SpawnerFrame(pick, own, ownQ)) return;
            const Vector3 me = LOCATOR::GET_TRANSFORM(SID("player")).Position;
            const float dx = me.x - own.x, dy = me.y - own.y, dz = me.z - own.z;
            if (dx * dx + dy * dy + dz * dz > kStartPlacedDist * kStartPlacedDist) {
                if (g_spot.placedMs) { g_spot.done = true; TO1_LOG("[start-spot] we left our start before the host's arrived - staying\n"); }
                return;                                        // our manager has not put us there yet
            }
            if (!g_spot.placedMs) g_spot.placedMs = now;
            if (now - g_spot.placedMs < kStartSettleMs || g_spotRx.encEpoch != epoch) return;
            g_spot.done = true;
            if (g_spotRx.manager != mgr) {
                TO1_LOG("[start-spot] host's manager %016llX != ours %016llX - staying\n", static_cast<unsigned long long>(g_spotRx.manager), static_cast<unsigned long long>(mgr));
                return;
            }
            if (!coop::DifferentStartSpawners(pick, g_spotRx.spawner)) return;
            Vector3 host;
            Quaternion hq;
            if (!SpawnerFrame(g_spotRx.spawner, host, hq)) {
                TO1_LOG("[start-spot] the host's start %016llX does not exist here - we stay\n", static_cast<unsigned long long>(g_spotRx.spawner));
                return;
            }
            Vector3 dst;
            int which = -1;
            if (!BesideSpot(host, hq, dst, which)) return;
            DC::Call<"set-symbol">(kStartSpawnVar, g_spotRx.spawner, mgr);   // the manager's later camera look-at / spawn tag use it too
            TeleportPlayer(dst, hq);
            const float sx = host.x - own.x, sz = host.z - own.z;
            TO1_LOG("[start-spot] our game put us %.0f m from the host's start - moved beside the host (spot %d)\n", std::sqrt(sx * sx + sz * sz), which);
        }
    }

    // NEVT_COOP_STARTSPOT -- the host's start pick, the newest encounter wins (TickStartSpot acts on it)
    void OnPartnerStartSpot(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        if (senderSlot != 0 || net::session::IsHost() || size < sizeof(CoopStartSpotEvent)) return;   // host is slot 0
        CoopStartSpotEvent e{};
        memcpy(&e, data, sizeof e);
        if (!CoopStartSpotOk(e) || e.spawner == kNullSpawner) return;   // a host still sends 'null before its pick
        if (g_spotRx.encEpoch && static_cast<int32_t>(e.encEpoch - g_spotRx.encEpoch) < 0) return;   // an older encounter's resend
        g_spotRx = e;
    }

    // ------------------------------------------------------------------ pose streaming (executions)
    // During an execution / finisher / stealth kill the partner's copy of us stood in an A-pose
    // although every animation counter was clean. For 5 s after such a hit our FINISHED pose (all
    // joint rotations after post-anim) goes to the partner ~30 times a second and is written
    // straight onto our copy there -- whatever the engine does internally, the pose matches.
    namespace {
        constexpr uint64_t kPoseStreamMs = 5000;
        constexpr float    kPoseInterval = 1.0f / 30.0f;

        void SendGunPoses(uint32_t sendMs);
    }

    bool ScoreScreenPose()
    {
        static uint32_t s_won = 0;   // the script takes its flag back while the level is still there: held until the Hideout or the next encounter
        const uint32_t e = coop::enemies::EncounterEpoch();
        const bool on = InNoReturn() && DC::Call<"get-boolean">(0x9BA4CCBFC1FB4935ull, SID("ss-post-encounter-flow-1")) == 1;
        if (on) s_won = e;
        else if (s_won != e || !InNoReturn() || InNoReturnHub()) s_won = 0;
        return on || s_won;
    }

    namespace {
        void TickPoseStream()
        {
            // the per-frame rig / joint-map checks moved to the caller (timed apart as PoseRigChecks)
            static float    s_next = 0.0f, s_nextMap = 0.0f;
            static uint32_t s_seq = 0, s_mapVer = 0;
            static bool     s_streaming = false;
            const uint64_t ex = net::hooks::LastLocalExecutionMs();
            const bool execActive = ex && GetTickCount64() - ex <= kPoseStreamMs;
            // in No Return the pose streams all the time (the partner's copy is a different character and is
            // animated by this pose alone); elsewhere only around executions / grabs, as before.
            const bool want = net::session::IsConnected() && (execActive || InNoReturn());
            if (!want) { s_streaming = false; return; }
            const float now = net::session::Now();                      // real time: the partner's clock may run while ours is slow
            if (now < s_next) return;
            s_next = frame::NextSend(s_next, now, kPoseInterval);       // a steady 30 Hz (g_clock + interval sent 26-28 Hz at 100-140 fps)
            if (ScoreScreenPose()) { s_streaming = false; return; }     // the copy keeps its last pose
            // our joint names: at once when streaming starts or our rig changes, then once a second (a lost datagram heals)
            uint32_t selSkel = 0, selVer = 0; uint16_t selCount = 0, selT0 = 0; float selBindY = 0.0f;
            static uint64_t sids[kCoopPoseJoints];
            if (NetGetPoseSelection(&selSkel, &selCount, &selT0, sids, &selVer, &selBindY) && (!s_streaming || selVer != s_mapVer || g_clock >= s_nextMap)) {
                static CoopPoseMapPayload mp;
                mp.skelId = selSkel; mp.count = selCount; mp.t0Pos = selT0; mp.bindRootY = selBindY;
                memcpy(mp.jointSids, sids, sizeof(uint64_t) * selCount);
                net::session::SendCoopPoseMap(&mp, CoopPoseMapWireSize(selCount));
                s_mapVer = selVer;
                s_nextMap = g_clock + 1.0f;
            }
            s_streaming = true;
            static float q[kCoopPoseJoints][4];
            float t0[3];
            int n = 0;
            uint32_t poseSkel = 0; bool mapped = false;
            if (!NetGetLocalPose(&n, t0, q, &poseSkel, &mapped)) return;
            if (!mapped && !execActive) return;           // an unmapped (joints 0..n-1) pose is only good for an identical rig, i.e. executions
            static CoopPosePayload pkt;
            pkt.seq = ++s_seq;
            pkt.skelId = poseSkel;
            pkt.count = static_cast<uint16_t>(n);
            pkt.flags = static_cast<uint8_t>((execActive ? kCoopPoseFlagExecution : 0) | (mapped ? kCoopPoseFlagMapped : 0));
            pkt.pad = 0;
            memcpy(pkt.t0, t0, sizeof t0);
            {   // send time + our root, for the receiver's playout clock (root and body pose on one timeline)
                const auto loc = LOCATOR::GET_LOCATOR(SID("player"));
                Vector3 pos{};
                if (!loc || loc == ~uintptr_t{0} || !LOCATOR::TRY_GET_LOCATOR_POSITION(loc, pos)) return;
                Quaternion qRoot{};
                const auto rotation = DC::Call<"get-locator-rotation">(loc);
                if (!San(rotation) || !SafeRead(rotation, &qRoot, sizeof qRoot)) return;
                const float norm = qRoot.x*qRoot.x + qRoot.y*qRoot.y + qRoot.z*qRoot.z + qRoot.w*qRoot.w;
                if (!frame::PoseRootOk(pos.x, pos.y, pos.z, norm)) return;
                const float meRot[4] = { qRoot.x, qRoot.y, qRoot.z, qRoot.w };
                pkt.sendMs = NetFrameClockMs();   // the pose's own frame time, our tick comes up to several ms later
                pkt.rootPos[0] = pos.x; pkt.rootPos[1] = pos.y; pkt.rootPos[2] = pos.z;
                pkt.rootRot = PackPoseQuat(meRot);
            }
            for (int j = 0; j < n; ++j) pkt.q[j] = PackPoseQuat(q[j]);
            net::session::SendCoopPose(&pkt, offsetof(CoopPosePayload, q) + sizeof(uint32_t) * n);
            SendGunPoses(pkt.sendMs);
        }
    }

    void OnPartnerPose(uint8_t senderSlot, const uint8_t* data, size_t size)
    {
        if (senderSlot >= kMaxNetPlayers || size < offsetof(CoopPosePayload, q)) return;
        static CoopPosePayload pkt;
        memcpy(&pkt, data, (std::min)(size, sizeof(pkt)));
        const int n = pkt.count;
        if (n <= 0 || n > kCoopPoseJoints || size < offsetof(CoopPosePayload, q) + sizeof(uint32_t) * n) return;
        if (!SaneNumber(pkt.t0[0]) || !SaneNumber(pkt.t0[1]) || !SaneNumber(pkt.t0[2])) return;
        static float q[kCoopPoseJoints][4];
        for (int j = 0; j < n; ++j) UnpackPoseQuat(pkt.q[j], q[j]);
        // the sender's root rides along (checked here: it becomes the copy's locator)
        float rootPos[3], rootRot[4];
        memcpy(rootPos, pkt.rootPos, sizeof rootPos);
        UnpackPoseQuat(pkt.rootRot, rootRot);
        bool rootOk = true;
        for (int k = 0; k < 3; ++k) rootOk = rootOk && std::isfinite(rootPos[k]) && std::fabs(rootPos[k]) < 1.0e6f;
        NetSetRemotePose(senderSlot, n, pkt.t0, q, pkt.skelId, static_cast<uint8_t>(pkt.flags & (kCoopPoseFlagExecution | kCoopPoseFlagMapped)),
                         pkt.sendMs, rootOk ? rootPos : nullptr, rootOk ? rootRot : nullptr);
        ++g_poseRx[senderSlot];
    }

    // The sender's joint names (one datagram): which joint each CoopPose slot belongs to.
    void OnPartnerPoseMap(uint8_t senderSlot, const uint8_t* data, size_t size)
    {
        if (senderSlot >= kMaxNetPlayers || size < kCoopPoseMapHeader) return;
        static CoopPoseMapPayload pkt;
        memcpy(&pkt, data, (std::min)(size, sizeof(pkt)));
        const int n = pkt.count;
        if (!posemap::PoseMapPacketOk(size, pkt.skelId, n, pkt.t0Pos)) return;
        uint64_t sids[kCoopPoseJoints];                   // aligned copy (the packet struct is packed)
        memcpy(sids, pkt.jointSids, sizeof(uint64_t) * n);
        float bindY = 0.0f;
        memcpy(&bindY, &pkt.bindRootY, sizeof bindY);
        NetSetRemotePoseMap(senderSlot, pkt.skelId, n, pkt.t0Pos, sids, std::isfinite(bindY) ? bindY : 0.0f);   // range-checked there
    }

    // ------------------------------------------------------------------ synced backpack take-off
    // Our backpack off the back (ProcessBackpack active: take it off -> on the ground -> back on, ~1.4 s each way) goes to
    // the partner as NEVT_COOP_BACKPACK: on each edge, then 20 Hz while it is off, nothing while it is worn. There the copy
    // of us loses its worn backpack and a backpack-ellie / backpack-abby prop stands where ours is, replaying its list.
    namespace {
        constexpr float kBackpackSendInterval = 1.0f / 30.0f;   // match partner character pose stream (30 Hz)
        constexpr int   kBackpackMaxSpawns = 8;          // per partner per session: a failing spawn must not loop
        constexpr float kBackpackSpawnRetry = 1.0f;      // a first open mid-stream retries a second later
        constexpr float kBackpackShowFallback = 0.5f;    // the prop shows by then even if nothing posed it
        constexpr float kBackpackHelloInterval = 2.0f;   // a worn update this often (its look: the partner pre-spawns the prop)
        constexpr float kBackpackParkDepth = 30.0f;      // the pre-spawned prop waits this far under the copy, hidden
        constexpr int   kBackpackPrewarmSpawns = 2;      // pre-spawn tries per prop life (spawns reset when it is killed)
        constexpr int   kBackpackLookWaits = 10;         // tries while a skin / character bag look loads, then its base look
        struct RemoteBackpack {
            bool       active = false, placed = false;
            float      lastRx = 0.0f, nextSpawnTry = 0.0f;
            int        spawns = 0;
            int        lookWaits = 0;                // spawn tries that found the bag look not resident yet
            uint8_t    lookKind = 0;
            StringId64 propSid = 0, puppetSid = 0;
            uintptr_t  puppetObj = 0;
            uint32_t   puppetPid = 0;                // its ProcessId -- heap compaction moves the object, not the pid
            uint64_t   hiddenMeshSid = 0;
            uint32_t   propShownBits = 0;            // the prop's sub-meshes that were up when we hid it
            float      tgtPos[3] = {}, tgtRot[4] = { 0.0f, 0.0f, 0.0f, 1.0f }, curPos[3] = {}, curRot[4] = { 0.0f, 0.0f, 0.0f, 1.0f };
            bool       shown = false;                // the prop is up (hidden until our list / pose is on it)
            float      openedAt = 0.0f;              // g_clock of this take-off's first update with a prop
            StringId64 copySid = 0;                  // the copy and our worn mesh, for the worn-bag hide at show time
            uint64_t   meshSid = 0;
            uint16_t   lastSeq = 0;                  // CoopBackpackEvent.seq of the last applied update
            bool       haveSeq = false;
        };
        RemoteBackpack g_rbp[kMaxNetPlayers];
        uint32_t g_bpEpoch = 0;
        bool     g_bpConnected = false;

        uintptr_t BpObjectOf(StringId64 sid)
        {
            return (sid && ENTITY::DOES_EXIST(sid)) ? static_cast<uintptr_t>(DcManager::LookupObject(sid)) : 0;
        }

        // the partner's backpack goes back on its copy; kill = the prop goes too (session / encounter over), else it is hidden
        void CloseRemoteBackpack(int slot, bool kill, const char* why)
        {
            RemoteBackpack& rb = g_rbp[slot];
            NetClearRemoteBackpackAnim(slot);
            if (rb.hiddenMeshSid) {
                const uintptr_t pobj = BpObjectOf(rb.puppetSid);
                if (!pobj || !NetSetCharacterBackpackMeshVisible(pobj, rb.hiddenMeshSid, true, &rb.hiddenMeshSid))
                    rb.hiddenMeshSid = 0;                // the copy is gone (a new copy wears it again)
            }
            if (const uintptr_t prop = BpObjectOf(rb.propSid)) {
                if (kill) ENTITY::KILL_ENTITY(rb.propSid);
                else if (rb.shown) NetSetAllMeshesVisible(prop, false, &rb.propShownBits);   // never shown = still hidden (keep its bits)
            }
            if (kill) { rb.propSid = 0; rb.propShownBits = 0; rb.spawns = 0; rb.nextSpawnTry = 0.0f; rb.haveSeq = false; rb.lookWaits = 0; }   // lookWaits
            if (rb.active) {
                NetForgetBackpackReplay(slot);
            }
            rb.active = false;
            rb.placed = false;
            rb.shown = false;
            rb.puppetObj = 0;
            rb.puppetPid = 0;
        }

        // the prop for this partner: spawned at its backpack's spot the first time it comes off (again when gone / other look)
        uintptr_t EnsureBackpackProp(int slot, uint8_t lookKind, bool* spawnedNow)
        {
            RemoteBackpack& rb = g_rbp[slot];
            *spawnedNow = false;
            if (rb.propSid && rb.lookKind == lookKind)
                if (const uintptr_t obj = BpObjectOf(rb.propSid)) return obj;
            if (g_clock < rb.nextSpawnTry || rb.spawns >= kBackpackMaxSpawns) return 0;
            rb.nextSpawnTry = g_clock + kBackpackSpawnRetry;
            if (rb.propSid && ENTITY::DOES_EXIST(rb.propSid)) ENTITY::KILL_ENTITY(rb.propSid);
            rb.propSid = 0;
            rb.lookKind = lookKind;
            const char* look = coop::backpack::BackpackLookName(lookKind);
            // a character / skin bag (not the two preloaded ones) spawns once all its actors are resident (a look
            // with missing assets crashes the spawn, exe+14F8607); the first check queues the loads, the 1 s retry checks again
            // 'backpack-rogue-ellie-base (Dina / Lev / Mel / Yara) and 'backpack-ellie-astro are plain meshes, no look2 entries: the engine takes
            // the name as the mesh (exe+15312A0) and finds the mesh's skeleton in the base bag's actors (exe+152FAE0)
            const char* baseLook = coop::backpack::BackpackLookName(coop::backpack::BackpackLookBaseKind(lookKind));
            const bool meshOnly = lookKind > 1 && !DcManager::LookupInModule(ToStringId64(look), SID("look2/characters"));
            const bool meshReady = !meshOnly || coop::nrlook::CheckOrQueueActor(look);
            int lookLoaded = 0, lookTotal = 0;
            const bool ownLook = lookKind > 1 && coop::nrlook::CheckOrQueueLook(ToStringId64(meshOnly ? baseLook : look), "bp-look", &lookLoaded, &lookTotal) && meshReady;
            if (lookKind > 1 && !ownLook) {
                if (lookTotal == 0 && rb.lookWaits < kBackpackLookWaits) rb.lookWaits = kBackpackLookWaits;   // no readable parts list: nothing to wait for
                if (++rb.lookWaits <= kBackpackLookWaits) return 0;
                look = baseLook;
                if (rb.lookWaits == kBackpackLookWaits + 1)
                    TO1_LOG("[backpack] the partner's backpack '%s' did not load in %d tries - '%s' is shown\n",
                        coop::backpack::BackpackLookName(lookKind), kBackpackLookWaits, look);
            }
            if (!ownLook && !DcManager::LookupInModule(ToStringId64(look), SID("look2/characters"))) {
                rb.spawns = kBackpackMaxSpawns;
                TO1_LOG("[backpack] the game has no '%s' - the partner's backpack is not shown\n", look);
                return 0;
            }
            ++rb.spawns;
            // spawn-attachable (exe+428620): look, parent process, name, class, spawn frame -> the new process's name id (0 = failed)
            // class 0 = NdAttachableObject only. ProcessBackpack crashed in its init (exe+1159114): the
            // attachable init block holds the spawn quaternion where ProcessBackpack reads its owner
            const uint64_t sid = DC::Call<"spawn-attachable">(MEMORY::ALLOC_STRING(look), 0ull, MEMORY::ALLOC_STRING(""),
                coop::backpack::BackpackPropClassSid(false),
                MEMORY::ALLOC_BOUND_FRAME(Vector3{ rb.tgtPos[0], rb.tgtPos[1], rb.tgtPos[2] },
                                          Quaternion{ rb.tgtRot[0], rb.tgtRot[1], rb.tgtRot[2], rb.tgtRot[3] }));
            const uintptr_t obj = (sid && sid != ~0ull) ? BpObjectOf(sid) : 0;
            if (sid && sid != ~0ull) rb.propSid = sid;       // even without an object: killed later if it turns up
            if (!obj) { TO1_LOG("[backpack] the partner's backpack '%s' could not be made\n", look); return 0; }
            rb.placed = false;
            rb.propShownBits = 0;
            *spawnedNow = true;
            return obj;
        }

        // the copy of the partner takes its worn backpack off (once; again when the copy is a new object)
        // moved out of ApplyPartnerBackpack: it runs when the prop shows (TickBackpack), not on the first update
        void HideCopyWornBackpack(uint8_t slot, StringId64 puppetSid, uint64_t meshSid)
        {
            RemoteBackpack& rb = g_rbp[slot];
            const uintptr_t pobj = BpObjectOf(puppetSid);
            // keyed on the copy's ProcessId: heap compaction moved the object 8x in Test #5 and each move re-hid and
            // re-logged (an unreadable pid falls back to the pointer)
            const uint32_t ppid = pobj ? Rd<uint32_t>(pobj + 0x94) : 0;
            if (pobj && (ppid ? ppid != rb.puppetPid : pobj != rb.puppetObj)) {
                rb.puppetObj = pobj;
                rb.puppetPid = ppid;
                rb.puppetSid = puppetSid;
                const bool hid = NetSetCharacterBackpackMeshVisible(pobj, meshSid, false, &rb.hiddenMeshSid);
                if (!hid) TO1_LOG("[backpack] the worn backpack of the partner's copy was not found - it stays on\n");
            }
            else if (pobj) rb.puppetObj = pobj;
        }

        // the prop made (hidden, under the copy) while the partner's backpack is still worn, so the first take-off
        // re-uses a settled prop like every later one. A prop spawned on the take-off itself ran without our list for its first
        // frames (client: propCase5 - replayed = 17/34/31/67/7 frames on new props, 0/0/6/0/4 on re-used ones; solo:
        // shown 444 ms after the spawn although our list was there at +45 ms) -- the bag at its bind pose above the head.
        void PrewarmBackpackProp(uint8_t slot, StringId64 puppetSid, uint8_t lookKind)
        {
            RemoteBackpack& rb = g_rbp[slot];
            if (rb.propSid && rb.lookKind == lookKind && BpObjectOf(rb.propSid)) return;   // made already (or re-used)
            if (rb.spawns >= kBackpackPrewarmSpawns) return;   // a failing spawn leaves the rest for the real take-off
            float pp[3] = {};
            const uintptr_t pobj = BpObjectOf(puppetSid);
            if (!pobj || !SafeRW(pobj + 0x130, pp, sizeof pp, false) || !std::isfinite(pp[0]) || !std::isfinite(pp[1]) || !std::isfinite(pp[2]))
                return;                                    // no copy yet: the next worn update tries again
            rb.tgtPos[0] = pp[0]; rb.tgtPos[1] = pp[1] - kBackpackParkDepth; rb.tgtPos[2] = pp[2];
            rb.tgtRot[0] = rb.tgtRot[1] = rb.tgtRot[2] = 0.0f; rb.tgtRot[3] = 1.0f;
            bool spawned = false;
            const uintptr_t prop = EnsureBackpackProp(slot, lookKind, &spawned);
            if (!prop || !spawned) return;
            NetSetAllMeshesVisible(prop, false, &rb.propShownBits);
            rb.shown = false;
        }

        // the receiver of one NEVT_COOP_BACKPACK update
        void ApplyPartnerBackpack(uint8_t slot, StringId64 puppetSid, const CoopBackpackEvent& e)
        {
            RemoteBackpack& rb = g_rbp[slot];
            rb.lastRx = g_clock;
            if (!e.active) {
                if (rb.active) CloseRemoteBackpack(slot, false, "partner put it back on");
                else PrewarmBackpackProp(slot, puppetSid, e.lookKind);   // a worn update
                return;
            }
            const bool opening = !rb.active;
            rb.active = true;
            if (opening) {
                NetClearRemoteBackpackAnim(slot);   // discard any old pose that arrived after close
                NetForgetBackpackReplay(slot);
            }
            memcpy(rb.tgtPos, e.pos, sizeof rb.tgtPos);
            memcpy(rb.tgtRot, e.rot, sizeof rb.tgtRot);
            // 1. the copy's worn backpack goes in the frame the prop shows (it went on the first update, up to ~250 ms
            //    before the prop had a pose -- the bag vanished from the back, then a bind-pose bag flashed above the head)
            rb.copySid = puppetSid;
            rb.meshSid = e.meshSid;
            if (rb.shown) HideCopyWornBackpack(slot, puppetSid, e.meshSid);
            // 2. the prop where the partner's backpack is (TickBackpack glides it there every frame)
            bool spawned = false;
            const uintptr_t prop = EnsureBackpackProp(slot, e.lookKind, &spawned);
            if (!prop) { NetClearRemoteBackpackAnim(slot); return; }
            NetKeepRemoteBackpackAwake(slot, prop);    // also on a 0-dword update
            NetSetRemoteBackpackFg(slot, Rd<uintptr_t>(prop + 0x1C0));   // hk_Case5 writes the pose stream onto it
            uintptr_t ac = 0; uint32_t skel = 0; int meshes = 0;
            NetGetObjectAnimInfo(prop, &ac, &skel, &meshes);
            if (opening || spawned) {
                // not shown here any more: TickBackpack shows it once our list or pose is on it (it showed the engine's
                // own bind pose -- the bag above the head -- until the first list). A new prop is hidden at once, its look's
                // sub-meshes kept for the show
                if (spawned) NetSetAllMeshesVisible(prop, false, &rb.propShownBits);
                rb.shown = false;
                rb.openedAt = g_clock;
            }
            // 3. its list (aligned copy: the packet struct is packed)
            uint32_t cmds[kCoopBackpackCmds];
            memcpy(cmds, e.cmds, sizeof(uint32_t) * e.cmdCount);
            if (ac && coop::backpack::ShouldApplyRemoteBackpackCmds(e.active != 0, e.cmdCount)) {
                NetSetRemoteBackpackAnim(slot, ac, e.bpSkelId, cmds, e.cmdCount);
            }
            else if (!ac) NetClearRemoteBackpackAnim(slot);   // an empty update keeps the last list (CloseRemoteBackpack clears it)
        }

        // one CoopBackpackPose packet from the partner: checked, unpacked, kept for hk_Case5
        bool StoreBackpackPose(uint8_t slot, const uint8_t* data, size_t size)
        {
            if (slot >= kMaxNetPlayers || size < offsetof(CoopBackpackPosePayload, q)) return false;
            static CoopBackpackPosePayload p;
            memcpy(&p, data, (std::min)(size, sizeof p));
            if (!coop::backpack::IsValidBackpackPoseHeader(p.seg, p.count) || size < coop::backpack::CoopBackpackPoseWireSize(p.count))
                return false;
            float t0[3];
            memcpy(t0, p.t0, sizeof t0);                 // aligned copy (the packet struct is packed)
            if (!SaneNumber(t0[0]) || !SaneNumber(t0[1]) || !SaneNumber(t0[2])) return false;
            static float q[kBpPoseJoints][4];
            for (int j = 0; j < p.count; ++j) UnpackPoseQuat(p.q[j], q[j]);
            NetSetRemoteBackpackPose(slot, p.seg, p.bpSkelId, p.count, t0, q);
            return true;
        }

        void TickBackpackSend()
        {
            static bool s_active = false;
            static float s_next = 0.0f;
            static uint64_t s_meshSid = 0;
            static uint16_t s_seq = 0;                   // CoopBackpackEvent.seq
            bool active = false;
            uint32_t skel = 0;
            int n = 0;
            float pos[3] = {}, rot[4] = { 0.0f, 0.0f, 0.0f, 1.0f };
            uint32_t cmds[kCoopBackpackCmds];
            uint64_t bagLook = 0;                        // our bag's look id (the partner spawns the same bag)
            const bool bagValid = NetReadLocalBackpack(&active, &skel, pos, rot, cmds, &n, &bagLook);
            if (!bagValid) return; // preserve last good state through loading
            const bool edge = active != s_active;
            static float s_nextHello = 0.0f;             // worn: one header-only update every 2 s (its look)
            const bool hello = frame::BackpackHello(bagValid, active, edge, g_clock, s_nextHello);
            if (!edge && !hello && (!active || g_clock < s_next)) return;    // worn: nothing else on the wire
            if (!active) s_nextHello = g_clock + kBackpackHelloInterval;
            s_active = active;
            s_next = g_clock + kBackpackSendInterval;
            if (edge && active) {
                const uint64_t m = DC::Call<"player-get-backpack-mesh">();
                s_meshSid = (m == ~0ull) ? 0 : m;
            }
            CoopBackpackEvent ev{};
            ev.active = active ? 1 : 0;
            ev.lookKind = coop::backpack::BackpackLookKindFromSid(bagLook, coop::backpack::BackpackLookKind(skel, net::session::LocalLook()));
            ev.cmdCount = static_cast<uint8_t>(active && n > 0 && n <= kCoopBackpackCmds ? n : 0);
            ev.seq = ++s_seq;
            ev.bpSkelId = skel;
            ev.meshSid = s_meshSid;
            memcpy(ev.pos, pos, sizeof ev.pos);
            memcpy(ev.rot, rot, sizeof ev.rot);
            if (ev.cmdCount) memcpy(ev.cmds, cmds, sizeof(uint32_t) * ev.cmdCount);
            net::session::SendEventRaw(NEVT_COOP_BACKPACK, &ev, static_cast<uint8_t>(CoopBackpackWireSize(ev.cmdCount)));
            if (active) {   // the joint pose per segment too, for a receiver that cannot replay our clips
                static uint16_t s_poseSeq = 0;
                static CoopBackpackPosePayload pp;
                for (int seg = 0; seg < kBpPoseSegs; ++seg) {
                    int len = 0;
                    if (!NetReadLocalBackpackPose(seg, &pp, &len)) continue;
                    pp.sendMs = NetAnimClockMs();
                    pp.seq = ++s_poseSeq;
                    net::session::SendCoopBackpackPose(&pp, static_cast<size_t>(len));
                }
            }
        }

        // ------------------------------------------------------------ every holstered weapon on the partner's copy
        // holsters only the copy's own (last held) weapon. The sender lists the weapons on its body (net-engine
        // ReadPlayerHolsteredWeapons); here each gets a weapon process made like the workbench table weapon and put on the
        // copy's holster point for its slot the way the engine does it for remote characters (exe+9105C0: GetHolsterFor +
        // GetOffset + attach) -- the copy's own weapon id is skipped (no doubles with / the hand).
        // the look each weapon of the partner is spawned with here (its gun skin or its art look), resolved once per change and copy on the
        // game thread. spawn 0 = its model is not loaded on this PC: requested and looked at again every second
        struct PartnerWeaponLooks {
            static constexpr int kCap = 64;   // a long session names over 16 (bottles and bats count too): a full table forgets skins
            uint64_t id[kCap] = {}, look[kCap] = {}, spawn[kCap] = {};
            coop::nrlook::WeaponLookCache cache[kCap] = {};
            int      evict = 0;
        };
        PartnerWeaponLooks g_pwl[kMaxNetPlayers];

        bool WeaponArtName(uint64_t weaponId, char (&name)[96])
        {
            const uint64_t def = DC::Call<"lookup-weapon-art-def">(weaponId, 1ull);   // 1 = 0 for an unknown id (exe+41AC8F)
            const uintptr_t p = (def && def != ~0ull) ? Rd<uintptr_t>(static_cast<uintptr_t>(def) + 0x38) : 0;
            return p && CopyJointName(reinterpret_cast<const char*>(p), name, sizeof name);
        }

        constexpr float kHolsterSendInterval = 0.5f;
        constexpr float kHolsterResend = 5.0f;           // an unchanged list again this often (a respawned copy / late joiner)
        constexpr int   kHolsterMaxSpawns = 32;          // consecutive failures per copy: a failing spawn must not loop
        struct RemoteHolster {
            CoopBackMount mount[kCoopHolsterMax] = {};
            // Reattach if a prop is replaced, even when its point name has not changed.
            uint32_t mountedPid[kCoopHolsterMax] = {};
            StringId64 mountedPoint[kCoopHolsterMax] = {};
            uint32_t mountedBag[kCoopHolsterMax] = {};   // the backpack prop it hangs on (0 = the body)
            bool retryMount[kCoopHolsterMax] = {};
            int        n = 0;
            StringId64 want[kCoopHolsterMax] = {};
            uint8_t    slot[kCoopHolsterMax] = {};
            StringId64 prop[kCoopHolsterMax] = {};       // our weapon process for want[i] (0 = none yet)
            bool       failed[kCoopHolsterMax] = {};     // engine spawn or rig mount failed
            coop::backpack::HolsterPreflight preflight[kCoopHolsterMax]{};
            uint32_t   copyPid = 0;
            int        spawns = 0;
            uint8_t    lastSeq = 0;
            bool       haveSeq = false;
            // the partner's upgrade bytes per holstered weapon id (NEVT_COOP_HOLSTER_MODS), kept across copies
            static constexpr int kMods = kCoopHolsterMax * 2;
            uint64_t   modsId[kMods] = {};
            uint64_t   modsMask[kMods] = {};
            uint8_t    mods[kMods][kCoopWeaponModBytes] = {};
            uint16_t   modsSeq[kMods] = {};
            int        modsEvict = 0;
            bool       modsDone[kCoopHolsterMax] = {};   // prop[i] carries its upgrades
            uint64_t   propLook[kCoopHolsterMax] = {};   // the look prop[i] was spawned with (0 = without its model)
            uint8_t    legStrap = 0;                     // CoopHolsterEvent.legStrap
            bool       bodySet = false;                  // its sub-meshes were set on this copy, since the last list
        };
        RemoteHolster g_rhol[kMaxNetPlayers];

        // Shared by a just-stowed hand weapon and separately spawned inventory props.
        // If this rig lacks the player's point, keep the engine's NPC fallback for this object.
        StringId64 MountCopyWeapon(RemoteHolster& r, int i, uintptr_t obj, uintptr_t copy)
        {
            if (i < 0 || i >= r.n) return net::engine::HolsterWeaponObject(obj, copy, 0);
            const uint32_t pid = Rd<uint32_t>(obj + 0x94);
            if (!pid) return 0;
            // the partner's backpack is off: its long guns, bow and big melee weapons hang on it (they stood in the air behind the copy's back)
            const RemoteBackpack& rb = g_rbp[&r - g_rhol];   // the same partner's
            const uintptr_t bag = rb.shown ? BpObjectOf(rb.propSid) : 0;
            const uint32_t bagPid = bag ? Rd<uint32_t>(bag + 0x94) : 0;
            if (r.mountedPid[i] == pid && r.mountedPoint[i] && r.mountedBag[i] == bagPid &&
                net::engine::GetWeaponAttachPoint(obj) == r.mountedPoint[i]) return r.mountedPoint[i];
            StringId64 point = bag ? net::engine::HangOnBackpack(obj, bag, r.slot[i], coop::backpack::BackpackLookBaseKind(rb.lookKind) == 1) : 0;
            if (!point && r.mount[i].point) point = net::engine::AttachBackMount(obj, copy, r.mount[i]);
            // A rig may still be loading. Retry a temporary NPC fallback on the next list refresh.
            r.retryMount[i] = r.mount[i].point && !point;
            if (!point) point = net::engine::HolsterWeaponObject(obj, copy, r.slot[i]);
            r.mountedPid[i] = pid;
            r.mountedPoint[i] = point;
            r.mountedBag[i] = bagPid;
            return point;
        }

        // keep one weapon's upgrades; a late resent (older) event for the same weapon is dropped
        void StoreHolsterMods(RemoteHolster& r, const CoopHolsterModsEvent& e, bool seqCheck)
        {
            const int k = coop::backpack::HolsterModsIndex(r.modsId, RemoteHolster::kMods, e.weaponId, r.modsEvict);
            if (k < 0) return;
            if (seqCheck && r.modsId[k] == e.weaponId && !coop::StatusSeqNewer(e.seq, r.modsSeq[k])) return;
            if (r.modsId[k] != e.weaponId && r.modsId[k]) ++r.modsEvict;
            r.modsId[k] = e.weaponId;
            r.modsMask[k] = e.attachMask;
            r.modsSeq[k] = e.seq;
            memcpy(r.mods[k], e.mods, kCoopWeaponModBytes);
            NotePartnerWeaponLook(static_cast<uint8_t>(&r - g_rhol), e.weaponId, e.look);   // after the seq check
            for (bool& d : r.modsDone) d = false;    // re-applied on the next frame (a no-op where nothing changed)
        }
        uint32_t g_holPropSeq = 0;

        void KillHolsterProps(RemoteHolster& r)
        {
            for (StringId64& p : r.prop) { if (p && ENTITY::DOES_EXIST(p)) ENTITY::KILL_ENTITY(p); p = 0; }
            for (bool& f : r.failed) f = false;
            for (auto& check : r.preflight) check = {};
            r.spawns = 0;
            memset(r.mountedPid, 0, sizeof r.mountedPid);
        }

        void ApplyHolsterList(uint8_t slot, const CoopHolsterEvent& e)
        {
            RemoteHolster& r = g_rhol[slot];
            const int n = (std::min)(static_cast<int>(e.count), kCoopHolsterMax);
            StringId64 ids[kCoopHolsterMax] = {};
            for (int i = 0; i < n; ++i) ids[i] = e.weapon[i];
            int from[kCoopHolsterMax];
            coop::backpack::MatchHolsterProps(r.want, r.n, ids, n, from);
            StringId64 prop[kCoopHolsterMax] = {};
            bool failed[kCoopHolsterMax] = {};
            coop::backpack::HolsterPreflight checks[kCoopHolsterMax]{};
            bool done[kCoopHolsterMax] = {};     // a prop that stays (same weapon id) keeps its upgrades applied
            for (int i = 0; i < n; ++i) if (from[i] >= 0) done[i] = r.modsDone[from[i]];
            uint64_t looks[kCoopHolsterMax] = {};   // a kept prop keeps the look it was spawned with
            for (int i = 0; i < n; ++i) if (from[i] >= 0) looks[i] = r.propLook[from[i]];
            for (int i = 0; i < n; ++i)
                if (from[i] >= 0) {
                    const int j = from[i];
                    prop[i] = r.prop[j];
                    checks[i] = r.preflight[j];
                    failed[i] = r.failed[j] && r.slot[j] == e.slot[i] && !memcmp(&r.mount[j], &e.mount[i], sizeof e.mount[i]);
                    r.prop[j] = 0;
                }
            for (StringId64& p : r.prop) { if (p && ENTITY::DOES_EXIST(p)) ENTITY::KILL_ENTITY(p); p = 0; }   // not on its body any more
            r.n = n;
            r.legStrap = e.legStrap;
            r.bodySet = false;
            // was a reset of every entry: the unchanged list comes again every 5 s (kHolsterResend), so each prop re-logged
            // "[holster-mods] ... got the partner's upgrades" every 5 s for the whole session
            memcpy(r.modsDone, done, sizeof done);
            for (int i = 0; i < kCoopHolsterMax; ++i) {
                if (i >= n || r.retryMount[i] || r.want[i] != ids[i] || r.slot[i] != e.slot[i] || memcmp(&r.mount[i], &e.mount[i], sizeof e.mount[i]))
                    r.mountedPid[i] = 0;
                r.retryMount[i] = false;
                r.mount[i] = i < n ? e.mount[i] : CoopBackMount{};
                r.want[i] = ids[i];
                r.slot[i] = i < n ? e.slot[i] : 0;
                r.prop[i] = prop[i];
                r.failed[i] = failed[i];
                r.preflight[i] = checks[i];
                r.propLook[i] = looks[i];
            }
        }

        void TickHolsterSend(bool connected)
        {
            static float s_next = 0.0f, s_sentAt = -100.0f;
            static uint8_t s_seq = 0;
            static int s_n = -1;
            static uint64_t s_ids[kCoopHolsterMax] = {};
            static uint8_t s_slots[kCoopHolsterMax] = {};
            static CoopBackMount s_mounts[kCoopHolsterMax] = {};
            // upgrade bytes already sent per weapon id (cleared with the link)
            static uint64_t s_modsId[kCoopHolsterMax * 2] = {}, s_modsMask[kCoopHolsterMax * 2] = {};
            static uint64_t s_modsLook[kCoopHolsterMax * 2] = {};
            static uint8_t s_mods[kCoopHolsterMax * 2][kCoopWeaponModBytes] = {};
            static int s_modsEvict = 0;
            static uint16_t s_modsSeq = 0;
            if (!connected) { s_n = -1; memset(s_modsId, 0, sizeof s_modsId); s_modsEvict = 0; return; }
            static uint64_t modsRoute = 0;
            const auto route = net::session::ConnectionGeneration();
            if (modsRoute != route) { modsRoute = route; s_n = -1; memset(s_modsId, 0, sizeof s_modsId); s_modsEvict = 0; }
            static uintptr_t s_held = 0;
            const uintptr_t held = net::engine::GetPlayerWeapon(NetPlayers::LocalPtr());
            const bool swapped = held != s_held;
            if (s_n >= 0 && !swapped && g_clock < s_next) return;
            s_held = held;
            // The held weapon can switch a few frames before the holster list settles.
            s_next = g_clock + (swapped ? 0.1f : kHolsterSendInterval);
            const uintptr_t player = ENTITY::DOES_EXIST(SID("player")) ? static_cast<uintptr_t>(DcManager::LookupObject(SID("player"))) : 0;
            uint64_t ids[kCoopHolsterMax] = {};
            uint8_t slots[kCoopHolsterMax] = {};
            uintptr_t objs[kCoopHolsterMax] = {};
            const int n = player ? net::engine::ReadPlayerHolsteredWeapons(player, ids, slots, kCoopHolsterMax, objs) : 0;
            for (int i = 0; i < n; ++i) {        // each holstered weapon's upgrades, once per change
                CoopHolsterModsEvent me{};
                if (!net::engine::ReadWeaponModsGuarded(objs[i], ids[i], me.mods, &me.attachMask)) continue;
                me.look = Rd<uint64_t>(objs[i] + 0x550);   // its gun skin
                const int k = coop::backpack::HolsterModsIndex(s_modsId, kCoopHolsterMax * 2, ids[i], s_modsEvict);
                if (k < 0 || (s_modsId[k] == ids[i] && s_modsMask[k] == me.attachMask && s_modsLook[k] == me.look && memcmp(s_mods[k], me.mods, kCoopWeaponModBytes) == 0)) continue;
                if (s_modsId[k] && s_modsId[k] != ids[i]) ++s_modsEvict;
                s_modsId[k] = ids[i];
                s_modsMask[k] = me.attachMask;
                s_modsLook[k] = me.look;
                memcpy(s_mods[k], me.mods, kCoopWeaponModBytes);
                me.seq = ++s_modsSeq;
                me.weaponId = ids[i];
                net::session::SendEventRaw(NEVT_COOP_HOLSTER_MODS, &me, static_cast<uint8_t>(sizeof me));
            }
            CoopHolsterEvent ev{};
            for (int i = 0; i < n; ++i)
                net::engine::ReadBackMount(objs[i], player, slots[i], ev.mount[i]);
            static uint8_t s_strap = 0;
            ev.legStrap = s_strap;
            if (const int shown = NetSubMeshShown(player, coop::nrlook::LegHolsterMesh(Rd<uint64_t>(player + 0x180))); shown >= 0)   // get-object-look
                ev.legStrap = static_cast<uint8_t>(1 + shown);
            const bool same = n == s_n && ev.legStrap == s_strap && memcmp(ids, s_ids, sizeof ids) == 0 && memcmp(slots, s_slots, sizeof slots) == 0
                && memcmp(s_mounts, ev.mount, sizeof s_mounts) == 0;
            if (same && !swapped && g_clock - s_sentAt < kHolsterResend) return;
            memcpy(s_mounts, ev.mount, sizeof s_mounts);
            s_strap = ev.legStrap;
            ev.seq = ++s_seq;
            ev.count = static_cast<uint8_t>(n);
            memcpy(ev.slot, slots, sizeof ev.slot);
            memcpy(ev.weapon, ids, sizeof ev.weapon);
            net::session::SendEventRaw(NEVT_COOP_HOLSTER, &ev, static_cast<uint8_t>(sizeof ev));
            s_sentAt = g_clock;
            s_n = n;
            memcpy(s_ids, ids, sizeof s_ids);
            memcpy(s_slots, slots, sizeof s_slots);
        }

        void TickHolsters(bool connected)
        {
            TickHolsterSend(connected);
            if (!connected) memset(g_pwl, 0, sizeof g_pwl);   // a new partner's skins come with its events
            bool spawnedThisFrame = false;               // one spawn per frame (spawn-weapon-process is not cheap)
            for (int s = 0; s < kMaxNetPlayers; ++s) {
                RemoteHolster& r = g_rhol[s];
                StringId64 copySid = 0;
                if (connected) { const NetPlayer& p = NetPlayers::BySlot(static_cast<uint8_t>(s)); if (p.IsActiveRemote() && p.spawned) copySid = p.npcSid; }
                const uintptr_t copy = copySid ? BpObjectOf(copySid) : 0;
                const uint32_t pid = copy ? Rd<uint32_t>(copy + 0x94) : 0;
                if (pid != r.copyPid) {                      // a new copy (or none): props go with the old one
                    KillHolsterProps(r); r.copyPid = pid; r.bodySet = false;
                    for (auto& c : g_pwl[s].cache) c = {};   // a new level can lack a model the last one had
                }
                if (!pid) { if (!connected) r = RemoteHolster{}; continue; }
                const uint64_t look = Rd<uint64_t>(copy + 0x180);
                if (r.legStrap && !r.bodySet) NetSetSubMeshShown(copy, coop::nrlook::LegHolsterMesh(look), r.legStrap == 2);
                // the astronaut suit: in No Return the game's script (ss-character-material-controller) raises the visor on 'player, never on our NPC copy
                if (look == SID("ellie-astro") && !r.bodySet) {
                    NetSetSubMeshShown(copy, SID("ellie-astro-visor"), true);
                    NetSetSubMeshShown(copy, SID("ellie-head-visor-up"), true);
                    if (NetSubMeshShown(copy, SID("ellie-head-visor-up")) == 1) NetSetSubMeshShown(copy, SID("ellie-head-astro"), false);   // never no head
                    DC::Call<"audio-set-gas-mask-flag">(copySid, SID("*futz-space-helmet*"));   // the voice in the helmet: ss-rogue-run does it for 'player only
                }
                r.bodySet = true;
                const StringId64 own = net::engine::GetCharacterWeaponIdGuarded(copy);   // in hand, or the last one holstered
                for (int i = 0; i < kCoopHolsterMax; ++i) {
                    const bool want = i < r.n && r.want[i] && r.want[i] != own;
                    uintptr_t obj = r.prop[i] ? BpObjectOf(r.prop[i]) : 0;
                    if (!want) {
                        if (r.prop[i] && ENTITY::DOES_EXIST(r.prop[i])) ENTITY::KILL_ENTITY(r.prop[i]);
                        r.prop[i] = 0;
                        continue;
                    }
                    // its model or the partner's gun skin came after the last try: made again with it
                    const uint64_t wantLook = coop::PartnerWeaponSpawnLook(static_cast<uint8_t>(s), r.want[i]);
                    if (wantLook != r.propLook[i]) { obj = 0; r.failed[i] = false; r.preflight[i] = {}; }
                    const bool spawning = !obj;
                    if (spawning) {
                        if (r.failed[i] || spawnedThisFrame || r.spawns >= kHolsterMaxSpawns || !r.preflight[i].Due(g_clock)) continue;
                        // spawn-weapon-process (exe+42A020) reads the art def (exe+1163AA0)+0x38 with no null check: unknown ids stop here
                        const uint64_t def = DC::Call<"lookup-weapon-art-def">(r.want[i], 1ull);
                        float cp[3] = {};
                        if (!def || def == ~0ull || !SafeRW(copy + 0x130, cp, sizeof cp, false)) {
                            r.preflight[i].Miss(g_clock);
                            continue;
                        }
                        r.preflight[i] = {};
                        spawnedThisFrame = true;
                        ++r.spawns;
                        if (r.prop[i] && ENTITY::DOES_EXIST(r.prop[i])) ENTITY::KILL_ENTITY(r.prop[i]);   // the old look's, or left by a failed try
                        char name[32];
                        std::snprintf(name, sizeof name, "pnr-hol-%d-%u", s, ++g_holPropSeq);
                        net::hooks::WeaponLookScope skin(r.want[i], wantLook);   // the partner's gun skin, not ours
                        const uint64_t sid = DC::Call<"spawn-weapon-process">(r.want[i],   // the workbench table weapon's arguments
                            MEMORY::ALLOC_BOUND_FRAME(Vector3{ cp[0], cp[1], cp[2] }, Quaternion{ 0.0f, 0.0f, 0.0f, 1.0f }),
                            1ull, 1ull, 1ull, MEMORY::ALLOC_STRING(name), 1ull, 0ull, 0ull, 0ull, 0ull, 0ull);
                        r.prop[i] = sid != ~0ull ? sid : 0;          // even without an object: killed later
                        r.propLook[i] = wantLook;
                        r.modsDone[i] = false;                       // a new prop needs its upgrades
                        obj = r.prop[i] ? BpObjectOf(r.prop[i]) : 0;
                        if (!obj) { r.failed[i] = true; continue; }
                    }
                    // on its holster point of this copy's rig (no-op while it is already there); a rig without it -> no prop
                    if (!MountCopyWeapon(r, i, obj, copy)) {
                        TO1_LOG("[partner] weapon %016llX has no holster point on the copy: not shown\n", static_cast<unsigned long long>(r.want[i]));
                        if (ENTITY::DOES_EXIST(r.prop[i])) ENTITY::KILL_ENTITY(r.prop[i]);
                        r.prop[i] = 0;
                        r.failed[i] = true;
                        continue;
                    }
                    // Only consecutive spawn failures count. The old lifetime budget stopped drawing
                    // stowed guns after 32 successful swaps in a long run.
                    if (spawning) r.spawns = 0;
                    // the partner's upgrades on this prop (written like the workbench table weapon's; once per prop / change)
                    if (!r.modsDone[i]) {
                        int k = -1;
                        for (int m = 0; m < RemoteHolster::kMods && k < 0; ++m) if (r.modsId[m] == r.want[i]) k = m;
                        if (k < 0) continue;     // none yet: the default look until they arrive
                        r.modsDone[i] = net::engine::ApplyWeaponModsGuarded(obj, r.want[i], r.mods[k], r.modsMask[k]);
                    }
                }
            }
        }

        void EnsureEquipmentRoute();

        void TickBackpack()
        {
            EnsureEquipmentRoute();
            const bool connected = net::session::IsRunning() && net::session::IsConnected();
            TickHolsters(connected);                     // every holstered weapon on the copy (also its cleanup)
            if (!connected) {
                if (g_bpConnected) {
                    g_bpConnected = false;
                    NetStopLocalBackpack();
                    for (int s = 0; s < kMaxNetPlayers; ++s) CloseRemoteBackpack(s, true, "session ended");
                }
                return;
            }
            if (!g_bpConnected) {
                // the client's spawn-attachable("backpack-ellie") returned 0 in Test #5 (a Jesse client never streamed
                // it): queue both prop looks on every connect (guarded Look2 walk + async actor loads, as for the partner's look)
                for (const char* look : { "backpack-ellie", "backpack-abby" }) {
                    if (!DcManager::LookupInModule(ToStringId64(look), SID("look2/characters"))) {
                        TO1_LOG("[backpack] the game has no '%s' - not preloaded\n", look);
                        continue;
                    }
                    coop::nrlook::CheckOrQueueLook(ToStringId64(look), "bp-preload");
                }
            }
            g_bpConnected = true;
            if (const uint32_t ep = coop::enemies::EncounterEpoch(); ep != g_bpEpoch) {
                g_bpEpoch = ep;
                for (int s = 0; s < kMaxNetPlayers; ++s)
                    if (g_rbp[s].active || g_rbp[s].propSid) CloseRemoteBackpack(s, true, "encounter changed");
            }
            TickBackpackSend();
            const float dt = TIME::GET_DELTA_TIME();
            for (int s = 0; s < kMaxNetPlayers; ++s) {
                RemoteBackpack& rb = g_rbp[s];
                if (!rb.active) continue;
                if (coop::backpack::BackpackActiveTimedOut(rb.active, g_clock, rb.lastRx)) {
                    CloseRemoteBackpack(s, false, "no packet for 1.5 s");
                    continue;
                }
                if (!rb.propSid || !ENTITY::DOES_EXIST(rb.propSid)) continue;
                const uintptr_t prop = BpObjectOf(rb.propSid);                    // kept for the show below
                if (prop) NetKeepRemoteBackpackAwake(s, prop);
                coop::backpack::BackpackFollow(rb.curPos, rb.curRot, rb.tgtPos, rb.tgtRot, dt, !rb.placed);
                rb.placed = true;
                // the streamed spot is the backpack's bind-pose height (above the partner's head in Test #5): lower
                // it by how far it is out from the partner, unless a replayed clip moves it itself
                float horiz = 0.0f;
                float pp[3] = {};
                if (const uintptr_t pobj = BpObjectOf(rb.copySid); pobj && SafeRW(pobj + 0x130, pp, sizeof pp, false)
                    && std::isfinite(pp[0]) && std::isfinite(pp[2]))
                    horiz = std::hypot(rb.curPos[0] - pp[0], rb.curPos[2] - pp[2]);
                const float drawY = rb.curPos[1] + coop::backpack::BackpackGroundOffsetY(horiz, NetHasBackpackReplayed(s));
                LOCATOR::SET_OBJECT_LOCATOR(rb.propSid, MEMORY::ALLOC_BOUND_FRAME(Vector3{ rb.curPos[0], drawY, rb.curPos[2] },
                    Quaternion{ rb.curRot[0], rb.curRot[1], rb.curRot[2], rb.curRot[3] }));
                // up (and the copy's worn bag off) once our list or pose has been applied to it, already at its spot;
                // hidden meshes do not stop its animation (HideAll exe+1482880 only clears visibility bytes, sleep is refused)
                if (prop && !rb.shown) {
                    const bool posed = NetHasBackpackReplayed(s);
                    if (posed || g_clock - rb.openedAt >= kBackpackShowFallback) {
                        NetSetAllMeshesVisible(prop, true, &rb.propShownBits);
                        rb.shown = true;
                        HideCopyWornBackpack(static_cast<uint8_t>(s), rb.copySid, rb.meshSid);
                    }
                    // hidden again every hidden frame: HideAll's flag writes reach only the draw instances / records that
                    // exist (exe+1486DD0 / exe+1481F10), a young prop's later ones would come up shown
                    else NetSetAllMeshesVisible(prop, false, nullptr);
                }
            }
        }
    }

    void OnPartnerBackpack(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        EnsureEquipmentRoute();
        if (senderSlot >= kMaxNetPlayers || size < kCoopBackpackHeader || !net::session::IsConnected()) return;
        CoopBackpackEvent e{};
        memcpy(&e, data, (std::min)(static_cast<size_t>(size), sizeof e));
        if (!coop::backpack::BackpackPacketOk(size, e)) {
            static int s_bad = 0;
            if (++s_bad <= 3)
                TO1_LOG("[backpack] slot %u: bad backpack packet dropped (%u bytes, cmdCount %u)\n", senderSlot, size, static_cast<unsigned>(e.cmdCount));
            return;
        }
        // the event channel hands a resent (lost) event over when it arrives, after newer ones (net-events.hpp
        // ReadBlock dispatches on the first sight of an id) -- an older update moved the bag back / reopened it for 1.5 s
        RemoteBackpack& rb = g_rbp[senderSlot];
        if (rb.haveSeq && !coop::StatusSeqNewer(e.seq, rb.lastSeq)) return;
        rb.haveSeq = true;
        rb.lastSeq = e.seq;
        NetPlayer& p = NetPlayers::BySlot(senderSlot);
        ApplyPartnerBackpack(senderSlot, (p.IsActiveRemote() && p.spawned) ? p.npcSid : 0, e);
    }

    void OnPartnerBackpackPose(uint8_t senderSlot, const uint8_t* data, size_t size)
    {
        EnsureEquipmentRoute();
        if (!net::session::IsConnected() || StoreBackpackPose(senderSlot, data, size)) return;
        static int s_bad = 0;
        if (++s_bad <= 3) TO1_LOG("[backpack] slot %u: bad backpack pose packet dropped (%zu bytes)\n", senderSlot, size);
    }

    void OnPartnerGunPose(uint8_t senderSlot, const uint8_t* data, size_t size)
    {
        if (!net::session::IsConnected() || NetAddRemoteGun(senderSlot, data, size)) return;
        static int s_bad = 0;
        if (++s_bad <= 3) TO1_LOG("[gun] slot %u: bad packet dropped (%zu bytes)\n", senderSlot, size);
    }

    StringId64 HolsterCopyWeapon(int slot, uintptr_t copy)
    {
        if (slot < 0 || slot >= kMaxNetPlayers) return 0;
        const uintptr_t obj = net::engine::GetCharacterWeaponGuarded(copy);
        if (!obj) return 0;
        RemoteHolster& r = g_rhol[slot];
        const int i = coop::backpack::HolsterIndex(r.want, r.n, Rd<uint64_t>(obj + 0x840));
        if (i < 0 && !net::engine::GetHeldFirearm(copy)) return 0;   // thrown, used up or broken: only a gun may hang before the list names it
        return MountCopyWeapon(r, i, obj, copy);
    }

    // NEVT_COOP_HOLSTER -- the weapons on the partner's body (TickHolsters makes / moves / kills the props)
    void OnPartnerHolster(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        EnsureEquipmentRoute();
        if (senderSlot >= kMaxNetPlayers || size < sizeof(CoopHolsterEvent) || !net::session::IsConnected()) return;
        CoopHolsterEvent e{};
        memcpy(&e, data, sizeof e);
        if (e.count > kCoopHolsterMax) return;
        for (int i = 0; i < e.count; ++i) if (e.slot[i] >= 8) return;
        RemoteHolster& r = g_rhol[senderSlot];
        if (r.haveSeq && static_cast<int8_t>(static_cast<uint8_t>(e.seq - r.lastSeq)) <= 0) return;   // a late resend (unordered events)
        r.haveSeq = true;
        r.lastSeq = e.seq;
        ApplyHolsterList(senderSlot, e);
    }

    // NEVT_COOP_HOLSTER_MODS -- one holstered weapon's upgrades (TickHolsters writes them onto its prop)
    void OnPartnerHolsterMods(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        EnsureEquipmentRoute();
        if (senderSlot >= kMaxNetPlayers || size < sizeof(CoopHolsterModsEvent) || !net::session::IsConnected()) return;
        CoopHolsterModsEvent e{};
        memcpy(&e, data, sizeof e);
        StoreHolsterMods(g_rhol[senderSlot], e, true);
    }

    // the partner's gun skins (net-hooks WeaponLookScope puts the resolved look on the spawn)
    void NotePartnerWeaponLook(uint8_t slot, uint64_t weaponId, uint64_t look)
    {
        if (slot >= kMaxNetPlayers || !weaponId) return;
        PartnerWeaponLooks& w = g_pwl[slot];
        const int k = coop::backpack::HolsterModsIndex(w.id, PartnerWeaponLooks::kCap, weaponId, w.evict);
        if (k < 0 || (w.id[k] == weaponId && w.look[k] == look)) return;
        if (w.id[k] && w.id[k] != weaponId) ++w.evict;
        w.id[k] = weaponId; w.look[k] = look; w.spawn[k] = 0; w.cache[k] = {};
    }

    uint64_t PartnerWeaponSpawnLook(uint8_t slot, uint64_t weaponId)
    {
        if (slot >= kMaxNetPlayers || !weaponId) return 0;
        PartnerWeaponLooks& w = g_pwl[slot];
        const int k = coop::backpack::HolsterModsIndex(w.id, PartnerWeaponLooks::kCap, weaponId, w.evict);
        if (w.id[k] != weaponId) NotePartnerWeaponLook(slot, weaponId, 0);   // nothing heard yet: its art look
        auto& cache = w.cache[k];
        const uint64_t now = GetTickCount64();
        if (cache.Due(now)) {
            using coop::nrlook::LookMatch;
            char name[96] = {};
            const bool known = WeaponArtName(weaponId, name), here = known && coop::nrlook::CheckOrQueueWeapon(name);
            if (known && (here ? cache.retryMs && !w.spawn[k] : !cache.retryMs))
                TO1_LOG("[partner] the model of weapon %016llX (%s) %s\n", static_cast<unsigned long long>(weaponId), name,
                    here ? "is here now: the gun is made again" : "is not loaded on this PC: requested");
            const uint64_t art = here ? ToStringId64(name) : 0;
            const auto match = !here ? LookMatch::Unavailable : !w.look[k] || w.look[k] == art ? LookMatch::Different :
                coop::nrlook::CompareLookAssets(w.look[k], art);
            cache.Record(match, now);
            w.spawn[k] = coop::backpack::WeaponSkinSpawnLook(w.look[k], art, match == LookMatch::Same);
        }
        return w.spawn[k];
    }

    bool WeaponArtReady(uint64_t weaponId)
    {
        char name[96] = {};
        if (!WeaponArtName(weaponId, name)) return false;
        int parts = 0;
        if (coop::nrlook::CheckOrQueueLook(ToStringId64(name), "companion-weapon", nullptr, &parts)) return true;
        if (!parts) MEMORY::LOAD_ACTOR(name, AssetType::Actor, false);   // no look2 entry (Manny's shotgun): the package itself
        return !parts;
    }

    // NEVT_COOP_RUNDIGEST -- stored; TickRunDigest compares it with ours
    void OnRunDigest(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        if (senderSlot >= kMaxNetPlayers || size < sizeof(CoopRunDigest)) return;
        CoopRunDigest d{};
        memcpy(&d, data, sizeof d);
        const auto route = net::session::ConnectionGeneration();
        if (g_rdRoute != route) {
            g_rdRoute = route;
            g_rdRxAny = false;
            std::memset(g_rdPair, 0, sizeof g_rdPair);
            std::memset(g_rdPend, 0, sizeof g_rdPend);
            std::memset(g_rdPendSeq, 0, sizeof g_rdPendSeq);
        }
        if (g_rdRxAny && !coop::StatusSeqNewer(d.seq, g_rdRx.seq)) return;
        g_rdRx = d;
        g_rdRxAny = true;
        g_rdRxMs = GetTickCount64();
    }

    // NEVT_COOP_SCORE
    void OnPartnerScore(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        if (senderSlot >= kMaxNetPlayers || size < sizeof(CoopScoreEvent)) return;
        CoopScoreEvent e{};
        memcpy(&e, data, sizeof e);
        coop::score::Values v;
        v.seconds = e.seconds;
        v.stunned = e.stunned;
        memcpy(v.n, e.n, sizeof v.n);
        memcpy(v.who, e.who, sizeof v.who);
        std::lock_guard lock(g_scoreMx);
        g_score.Receive(e.encEpoch, e.seq, e.isResult == 1, v);
    }

    // NEVT_COOP_PAUSE -- stored (newest seq wins); ApplyBarrierClock / TickSharedPause act on it
    void OnPartnerPause(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        if (senderSlot >= kMaxNetPlayers || size < sizeof(CoopPauseEvent)) return;
        CoopPauseEvent e{};
        memcpy(&e, data, sizeof e);
        const auto route = net::session::ConnectionGeneration();
        if (g_pauseRoute != route) { g_pp = {}; g_pauseRoute = route; }
        if (g_pp.any && !coop::StatusSeqNewer(e.seq, g_pp.seq)) return;   // a late resend
        const uint64_t now = GetTickCount64();
        if (e.paused > 1 || e.menu > e.paused) return;
        if (e.paused && (!g_pp.reported || g_pp.menu != bool(e.menu))) g_pp.sinceMs = now;               // the 120 s cap counts from the pause edge, not the heartbeats
        g_pp.any = true;
        g_pp.seq = e.seq;
        g_pp.reported = e.paused != 0;
        g_pp.menu = e.menu != 0;
        g_pp.rxMs = now;
    }

    // ------------------------------------------------------------------ synced hideout workbench
    // The hideout bench (ss-workbench) runs only on the PC of the player using it: it lights that PC's bench lamp
    // (23743276E2D84A3E) and swaps the player's weapon for a "workbench-<art>" weapon process that sits on the table
    // (F86FFB54989FC695), so the partner saw neither. Now the user sends NEVT_COOP_WORKBENCH (on change + 20 Hz) and the
    // partner's PC lights its OWN bench lamp ('turn-on-light / 'turn-off-light, handled by its idle bench in
    // wait-for-player) and shows a weapon prop where the user's table weapon is. The bag on the table already syncs
    // (workbench-enter swaps in the anim backpack, so ProcessBackpack is active and NEVT_COOP_BACKPACK runs).
    namespace {
        constexpr StringId64 kWbBenches[] = { SID("t2r-hub-theater-workbench-1"), SID("t2r-hub-aquarium-workbench-1") };
        constexpr StringId64 kWbTableWeaponVar = 0xCB6967E7FD33222Bull;   // ss-workbench symbol: the weapon on the table
        // the bench module's ddicts (weapon id -> boxed process name, F86FFB54989FC695) and its tools symbol
        // (54B95D06057EF226). The table copy is spawned with spawn-weapon-process 7th arg 1 = name + "-%d" (Weapon_SpawnFromInfo
        // exe+115E610, info+0x130), so the exact name "workbench-<art>" never existed: read the bench's own ddict.
        constexpr StringId64 kWbTableDict = 0xC60E8099D9BEB041ull;
        constexpr StringId64 kWbPartsDict = 0xC2894D057DC747AFull;
        constexpr StringId64 kWbToolsVar  = 0x9E12A5A89D3B3928ull;
        constexpr float kWbSendInterval = 1.0f / 20.0f;
        constexpr float kWbShownRadius = 3.0f;    // a hidden table weapon waits at offset-locator(0,-5,0) under the bench
        constexpr int   kWbMaxSpawns = 8;         // per visit: a failing spawn must not loop

        struct LocalWorkbench { StringId64 bench = 0, weapon = 0, tableSid = 0, partsSid = 0, toolsSid = 0; bool inBench = false; };   // parts, tools
        struct RemoteWorkbench {
            CoopWorkbenchEvent ev{};
            bool       active = false, lightsSent = false, placed = false, propShown = false, copyWpnHidden = false;
            float      lastRx = 0.0f, nextSpawnTry = 0.0f, nextHide = 0.0f;
            int        spawns = 0;
            StringId64 propSid = 0, propWeapon = 0, puppetSid = 0;
            uint64_t   propLook = 0;                     // the look propSid was spawned with (0 = its art look)
            uint32_t   propShownBits = 0;
            float      curPos[3] = {}, curRot[4] = { 0.0f, 0.0f, 0.0f, 1.0f };
            // the parts prop
            StringId64 partsSid = 0, partsLook = 0;
            bool       partsShown = false, partsPlaced = false, partsMaskSet = false;
            int        partsSpawns = 0;
            float      nextPartsTry = 0.0f;
            uint32_t   partsMask = 0;
            float      partsPos[3] = {}, partsRot[4] = { 0.0f, 0.0f, 0.0f, 1.0f };
        };
        LocalWorkbench  g_lwb;
        RemoteWorkbench g_rwb[kMaxNetPlayers];
        // Keep the last accepted sequence across close/timeout, including an exit received before an open.
        struct BenchOrder { uint16_t seq = 0; bool valid = false; };
        BenchOrder g_wbOrder[kMaxNetPlayers];
        bool     g_wbRunning = false;
        float    g_wbNextRead = 0.0f;
        uint32_t g_wbPropSeq = 0;
        // the partner's bench objects here (its props, our tools while mirrored) -> audiosync skips their own anim sounds.
        // shortcut: one set for all slots (the last remote wins), fine for the 2-player game; per slot if PNR ever goes > 2
        uint64_t g_wbMirrorSids[3] = {};

        StringId64 HereWorkbench()
        {
            for (const StringId64 b : kWbBenches) if (ENTITY::DOES_EXIST(b)) return b;
            return 0;
        }

        // a bench ddict entry: ddict-get (exe+1BD6C70) returns a 16-byte boxed copy, value at +0 (new-boxed-value 7 =
        // the process name). 0 = no entry / not a live process
        StringId64 WbDictProc(StringId64 dict, StringId64 key)
        {
            const uint64_t box = key ? DC::Call<"ddict-get">(dict, key) : 0;
            StringId64 sid = 0;
            if (!box || box == ~0ull || !SafeRW(box, &sid, sizeof sid, false)) return 0;
            return (sid && ENTITY::DOES_EXIST(sid)) ? sid : 0;
        }

        void KillWorkbenchProp(RemoteWorkbench& r)
        {
            if (r.propSid && ENTITY::DOES_EXIST(r.propSid)) ENTITY::KILL_ENTITY(r.propSid);
            r.propSid = 0; r.propWeapon = 0; r.propShown = false; r.propShownBits = 0; r.placed = false;
        }

        // undo everything the partner's visit did here: lamp off (unless we use the bench ourselves), prop gone, copy armed
        void CloseRemoteWorkbench(int slot, const char* why)
        {
            RemoteWorkbench& r = g_rwb[slot];
            const StringId64 here = HereWorkbench();
            if (r.lightsSent && here && !g_lwb.inBench) DC::Call<"send-event">(SID("turn-off-light"), here);
            if (r.copyWpnHidden && r.puppetSid && ENTITY::DOES_EXIST(r.puppetSid)) DC::Call<"npc-set-weapon-visible">(r.puppetSid, 1ull);
            KillWorkbenchProp(r);
            if (r.partsSid && ENTITY::DOES_EXIST(r.partsSid)) ENTITY::KILL_ENTITY(r.partsSid);
            if (r.active) TO1_LOG("[workbench] the partner is done there (%s)\n", why);
            NetShowRemoteGun(slot, 1, 0, 0);
            NetShowRemoteGun(slot, 2, 0, 0);
            r = RemoteWorkbench{};
        }

        // the partner's table weapon here: a weapon process made the way the bench makes its own (spawn-weapon-process)
        uintptr_t EnsureWorkbenchProp(int slot, StringId64 weapon, const float pos[3], const float rot[4])
        {
            RemoteWorkbench& r = g_rwb[slot];
            const uint64_t look = coop::PartnerWeaponSpawnLook(static_cast<uint8_t>(slot), weapon);
            if (r.propSid && r.propWeapon == weapon && r.propLook == look)   // else its model or the partner's gun skin came since
                if (const uintptr_t obj = BpObjectOf(r.propSid)) return obj;
            if (g_clock < r.nextSpawnTry || r.spawns >= kWbMaxSpawns) return 0;
            r.nextSpawnTry = g_clock + 1.0f;
            KillWorkbenchProp(r);
            // spawn-weapon-process (exe+42A020) reads the art def (exe+1163AA0)+0x38 with no null check: unknown ids stop here
            const uint64_t def = DC::Call<"lookup-weapon-art-def">(weapon, 1ull);
            if (!def || def == ~0ull) {
                r.spawns = kWbMaxSpawns;
                TO1_LOG("[workbench] the partner's weapon %016llX does not exist here - no weapon on the table\n", static_cast<unsigned long long>(weapon));
                return 0;
            }
            ++r.spawns;
            char name[32];
            std::snprintf(name, sizeof name, "pnr-wb-%d-%u", slot, ++g_wbPropSeq);   // unique: a killed prop may linger a frame
            // the bench's own arguments: weapon, bound frame (exe+133DB30 reads it as a BoundFrame), 1, 1 = its art look, 1,
            // name, 1, 0, no extra parts
            net::hooks::WeaponLookScope skin(weapon, look);   // the partner's gun skin, not ours
            const uint64_t sid = DC::Call<"spawn-weapon-process">(weapon,
                MEMORY::ALLOC_BOUND_FRAME(Vector3{ pos[0], pos[1], pos[2] }, Quaternion{ rot[0], rot[1], rot[2], rot[3] }),
                1ull, 1ull, 1ull, MEMORY::ALLOC_STRING(name), 1ull, 0ull, 0ull, 0ull, 0ull, 0ull);
            const uintptr_t obj = (sid && sid != ~0ull) ? BpObjectOf(sid) : 0;
            if (!obj) TO1_LOG("[workbench] the partner's weapon %016llX on the table could not be made\n", static_cast<unsigned long long>(weapon));
            if (sid && sid != ~0ull) { r.propSid = sid; r.propWeapon = weapon; }   // even without an object: killed later
            r.propLook = look;
            if (!obj) return 0;
            r.spawns = 0;
            r.propShown = true;
            return obj;
        }

        // the partner's parts object here, made the way the bench makes a non-weapon one (spawn-object exe+D61020:
        // look, type, BoundFrame*, name, unique-suffix 0, no extra args) with the sender's look (get-object-look +0x180)
        uintptr_t EnsureWorkbenchParts(int slot, StringId64 look, const float pos[3], const float rot[4])
        {
            RemoteWorkbench& r = g_rwb[slot];
            if (r.partsSid && r.partsLook == look)
                if (const uintptr_t obj = BpObjectOf(r.partsSid)) return obj;
            if (!look || g_clock < r.nextPartsTry || r.partsSpawns >= kWbMaxSpawns) return 0;
            r.nextPartsTry = g_clock + 1.0f;
            if (r.partsSid && ENTITY::DOES_EXIST(r.partsSid)) ENTITY::KILL_ENTITY(r.partsSid);
            r.partsSid = 0; r.partsShown = false; r.partsPlaced = false; r.partsMaskSet = false;
            // the other gear group's parts are not loaded here: asked for once a second until they are (an unreadable look: all = 0)
            if (int here = 0, all = 0; !coop::nrlook::CheckOrQueueLook(look, "bench-parts", &here, &all) && all) return 0;
            ++r.partsSpawns;
            char name[32];
            std::snprintf(name, sizeof name, "pnr-wbp-%d-%u", slot, ++g_wbPropSeq);
            const uint64_t sid = DC::Call<"spawn-object">(look, SID("SimpleObject"),
                MEMORY::ALLOC_BOUND_FRAME(Vector3{ pos[0], pos[1], pos[2] }, Quaternion{ rot[0], rot[1], rot[2], rot[3] }),
                MEMORY::ALLOC_STRING(name), 0ull, 0ull, 0ull, 0ull, 0ull);
            const uintptr_t obj = (sid && sid != ~0ull) ? BpObjectOf(sid) : 0;
            if (!obj) TO1_LOG("[workbench] the partner's parts %016llX on the table could not be made\n", static_cast<unsigned long long>(look));
            if (sid && sid != ~0ull) { r.partsSid = sid; r.partsLook = look; }
            if (!obj) return 0;
            r.partsSpawns = 0;                              // only failures in a row count: every gun it lays there has its own parts
            r.partsShown = true;
            return obj;
        }

        // the receiver of one NEVT_COOP_WORKBENCH update; TickWorkbench applies it per frame
        void ApplyPartnerWorkbench(int slot, StringId64 puppetSid, const CoopWorkbenchEvent& e)
        {
            RemoteWorkbench& r = g_rwb[slot];
            r.lastRx = g_clock;
            // before EnsureWorkbenchProp. Only a packet with kWbMods has the look: the first 1.4 s of a visit would undo the gun's skin
            if (e.flags & kWbMods) NotePartnerWeaponLook(static_cast<uint8_t>(slot), e.weapon, e.look);
            if (!(e.flags & kWbActive) || !g_lwb.bench || e.bench != g_lwb.bench) {   // Shared Hideout off: another hub
                if (r.active) CloseRemoteWorkbench(slot, (e.flags & kWbActive) ? "not our bench" : "partner left the bench");
                return;
            }
            if (!r.active)
                TO1_LOG("[workbench] the partner is at the workbench\n");
            r.active = true;
            r.ev = e;
            r.puppetSid = puppetSid;
        }

        void ReadLocalWorkbench()
        {
            LocalWorkbench& l = g_lwb;
            l.bench = HereWorkbench();
            if (!l.bench) { l = LocalWorkbench{}; return; }
            // 'player 'in-workbench: fact-set 1 / 0 at the start of workbench-enter / workbench-exit (and trap-mode)
            l.inBench = DC::Call<"fact-bool">(SID("player"), SID("in-workbench"), 0ull) == 1;
            if (l.inBench) {
                const uint64_t w = DC::Call<"get-symbol">(kWbTableWeaponVar, l.bench);
                if (w != ~0ull) l.weapon = w;
                // the bench's own ddicts (every upgradeable weapon has a table copy + parts, the unused ones 5 m below)
                if (const StringId64 t = WbDictProc(kWbTableDict, l.weapon)) l.tableSid = t;
                l.partsSid = WbDictProc(kWbPartsDict, l.weapon);
                const uint64_t tools = DC::Call<"get-symbol">(kWbToolsVar, l.bench);
                l.toolsSid = (tools != ~0ull) ? tools : 0;
            }
            else if (!l.tableSid || !ENTITY::DOES_EXIST(l.tableSid)) { l.weapon = 0; l.tableSid = 0; l.partsSid = 0; }   // the exit kills the props last
        }

        void TickWorkbenchSend()
        {
            static bool s_active = false, s_lights = false, s_pose = false;
            static StringId64 s_weapon = 0;
            const LocalWorkbench& l = g_lwb;
            const uintptr_t tw = BpObjectOf(l.tableSid);
            const bool active = l.bench && (l.inBench || tw);
            float pos[3] = {}, rot[4] = { 0.0f, 0.0f, 0.0f, 1.0f }, ppos[3] = {}, prot[4] = { 0.0f, 0.0f, 0.0f, 1.0f };
            // WORLD locators (get-object-locator -> BoundFrame_GetWorldLocator exe+133DB30); +0x130 is the bound
            // frame's binding part, wrong for a prop attached to the player's hand
            const Vector3 benchPos = active ? LOCATOR::GET_TRANSFORM(l.bench).Position : Vector3{};
            auto outNearBench = [&](StringId64 sid, float* p, float* q) {
                if (!active || !sid || !ENTITY::DOES_EXIST(sid)) return false;
                const Transform t = LOCATOR::GET_TRANSFORM(sid);
                p[0] = t.Position.x; p[1] = t.Position.y; p[2] = t.Position.z;
                q[0] = t.Rotation.x; q[1] = t.Rotation.y; q[2] = t.Rotation.z; q[3] = t.Rotation.w;
                return coop::backpack::WorkbenchPoseOk(p, q)
                    && std::hypot(p[0] - benchPos.x, p[1] - benchPos.y, p[2] - benchPos.z) < kWbShownRadius;
            };
            const bool shown = tw && outNearBench(l.tableSid, pos, rot);
            const bool partsOut = outNearBench(l.partsSid, ppos, prot);
            CoopWorkbenchEvent ev{};
            ev.bench = l.bench;
            ev.weapon = active ? l.weapon : 0;
            if (active) ev.flags |= kWbActive;
            if (active && l.inBench) ev.flags |= kWbLights;
            if (shown) {
                ev.flags |= kWbWeaponPose;
                memcpy(ev.pos, pos, sizeof ev.pos);
                memcpy(ev.rot, rot, sizeof ev.rot);
                uint8_t mods[kCoopWeaponModBytes];
                uint64_t mask = 0;
                if (net::engine::ReadWeaponModsGuarded(tw, l.weapon, mods, &mask)) {
                    ev.flags |= kWbMods;
                    ev.attachMask = mask;
                    ev.look = Rd<uint64_t>(tw + 0x550);   // its look = our gun skin (Weapon init exe+1164A00)
                    memcpy(ev.mods, mods, sizeof ev.mods);
                }
            }
            // the parts object (look, place, which sub-meshes apply-upgrade has revealed with set-mesh-visible)
            uint32_t meshBits = 0;
            int meshCount = 0;
            if (partsOut && NetGetMeshShownBits(BpObjectOf(l.partsSid), &meshBits, &meshCount) && meshCount <= 32) {
                const uint64_t look = DC::Call<"get-object-look">(l.partsSid, 0ull);
                if (look && look != ~0ull) {
                    ev.flags |= kWbParts;
                    ev.partsLook = look;
                    memcpy(ev.partsPos, ppos, sizeof ev.partsPos);
                    memcpy(ev.partsRot, prot, sizeof ev.partsRot);
                    ev.partsMeshMask = meshBits;
                    ev.partsMeshCount = static_cast<uint8_t>(meshCount);
                }
            }
            {   // our bench objects' anim sounds go out anchored on the bench (audiosync NEVT_COOP_OBJSFX)
                const uint64_t ours[3] = { l.tableSid, l.partsSid, active ? l.toolsSid : 0 };
                coop::audio::SetWorkbenchObjects(active ? l.bench : 0, ours, g_wbMirrorSids);
            }
            const bool lights = (ev.flags & kWbLights) != 0;
            const bool edge = active != s_active || lights != s_lights || shown != s_pose || ev.weapon != s_weapon;
            if (!edge && !active) return;           // nothing on the wire away from the bench
            s_active = active; s_lights = lights; s_pose = shown; s_weapon = ev.weapon;
            static uint16_t packetSeq = 0;
            ev.seq = ++packetSeq;
            net::session::SendEvent(NEVT_COOP_WORKBENCH, ev);
            if (edge)
                TO1_LOG("[workbench] we %s, weapon %016llX\n", active ? "are at the workbench" : "left the workbench", static_cast<unsigned long long>(ev.weapon));
        }

        // the moving parts of our gun, of the gun on the workbench and of the loose parts beside it, with the time of the body pose just sent
        void SendGunPoses(uint32_t sendMs)
        {
            static gunpose::Sender s_out[kGunKinds];
            static std::unordered_set<uint64_t> s_said;                          // once per gun and kind
            uintptr_t gun = net::engine::GetPlayerWeapon(NetPlayers::LocalPtr());
            if (gun && Rd<uintptr_t>(gun) == g_base + 0x2DAC588) gun = 0;        // a bow: more moving joints than a packet holds
            const uintptr_t obj[kGunKinds] = { gun, BpObjectOf(g_lwb.tableSid), BpObjectOf(g_lwb.partsSid) };
            const uint64_t  id[kGunKinds]  = { gun ? Rd<uint64_t>(gun + 0x840) : 0, g_lwb.weapon, obj[2] ? Rd<uint64_t>(obj[2] + 0x180) : 0 };
            for (int k = 0; k < kGunKinds; ++k) {
                CoopGunPosePayload p{};
                const int moved = NetReadLocalGun(k, obj[k], &p);
                if (moved < 0 || !id[k]) continue;
                p.sendMs = sendMs;
                p.id = id[k];
                p.kind = static_cast<uint8_t>(k);
                // the magazine the engine hides on our side after the pose (exe+1923E30): the flag and the joint's number
                if (k == 0 && Rd<uint8_t>(gun + 0xD09)) gunpose::Hide(p, Rd<int16_t>(gun + 0xCB0));
                if (moved && s_said.insert(id[k] + k).second)
                    TO1_LOG("[gun] our %016llX (%d): %d parts %s\n", static_cast<unsigned long long>(id[k]), k, moved, moved > kGunJoints ? "are too many, NOT sent" : "sent");
                if (moved <= kGunJoints && s_out[k].Due(p, g_clock)) net::session::SendCoopGunPose(&p, gunpose::WireSize(p.count));
            }
        }

        void TickWorkbench()
        {
            const bool connected = net::session::IsRunning() && net::session::IsConnected();
            if (!connected) {
                if (g_wbRunning) {
                    g_wbRunning = false;
                    for (int s = 0; s < kMaxNetPlayers; ++s) CloseRemoteWorkbench(s, "session ended");
                    for (auto& order : g_wbOrder) order = {};
                    g_lwb = LocalWorkbench{};
                    const uint64_t none[3] = {};
                    memset(g_wbMirrorSids, 0, sizeof g_wbMirrorSids);
                    coop::audio::SetWorkbenchObjects(0, none, none);
                }
                return;
            }
            g_wbRunning = true;
            if (g_clock >= g_wbNextRead) {
                g_wbNextRead = g_clock + kWbSendInterval;
                ReadLocalWorkbench();
                TickWorkbenchSend();
            }
            const StringId64 here = g_lwb.bench;
            const float dt = TIME::GET_DELTA_TIME();
            memset(g_wbMirrorSids, 0, sizeof g_wbMirrorSids);   // refilled by the active slots below
            for (int s = 0; s < kMaxNetPlayers; ++s) {
                RemoteWorkbench& r = g_rwb[s];
                if (!r.active) continue;
                if (coop::backpack::BackpackActiveTimedOut(true, g_clock, r.lastRx)) { CloseRemoteWorkbench(s, "no packet for 1.5 s"); continue; }
                if (!here) { CloseRemoteWorkbench(s, "no bench here"); continue; }
                const CoopWorkbenchEvent& e = r.ev;         // e.bench == our bench (ApplyPartnerWorkbench)
                // 1. our own bench lamp, through our idle bench's event handler (local lights only)
                // shortcut: while we use the bench ourselves our own enter/exit owns the lamp; if we leave first it stays
                // off until the partner's next visit -- re-send on our bench's return to wait-for-player if that shows up
                const bool wantLights = (e.flags & kWbLights) != 0;
                if (wantLights != r.lightsSent && !g_lwb.inBench) {
                    DC::Call<"send-event">(wantLights ? SID("turn-on-light") : SID("turn-off-light"), here);
                    r.lightsSent = wantLights;
                }
                // 2. its weapon on the table, where the partner's is
                const bool show = (e.flags & kWbWeaponPose) != 0 && e.weapon != 0;
                float tgtPos[3], tgtRot[4];
                memcpy(tgtPos, e.pos, sizeof tgtPos);       // aligned copies (the packet struct is packed)
                memcpy(tgtRot, e.rot, sizeof tgtRot);
                const uintptr_t prop = show ? EnsureWorkbenchProp(s, e.weapon, tgtPos, tgtRot) : BpObjectOf(r.propSid);
                const bool see = show && !g_lwb.inBench;    // at our own bench our own gun lies there
                if (prop && see != r.propShown) { NetSetAllMeshesVisible(prop, see, &r.propShownBits); r.propShown = see; }
                if (prop && show) {
                    if (see && (e.flags & kWbMods)) {
                        uint8_t mods[kCoopWeaponModBytes];
                        memcpy(mods, e.mods, sizeof mods);
                        net::engine::ApplyWeaponModsGuarded(prop, e.weapon, mods, e.attachMask);   // writes only on a change
                    }
                    coop::backpack::BackpackFollow(r.curPos, r.curRot, tgtPos, tgtRot, dt, !r.placed);
                    r.placed = true;
                    LOCATOR::SET_OBJECT_LOCATOR(r.propSid, MEMORY::ALLOC_BOUND_FRAME(Vector3{ r.curPos[0], r.curPos[1], r.curPos[2] },
                        Quaternion{ r.curRot[0], r.curRot[1], r.curRot[2], r.curRot[3] }));
                }
                // 2b. its parts object, with the sub-meshes the sender's apply-upgrade has revealed
                const bool showParts = (e.flags & kWbParts) != 0 && !g_lwb.inBench;
                float pPos[3], pRot[4];
                memcpy(pPos, e.partsPos, sizeof pPos);
                memcpy(pRot, e.partsRot, sizeof pRot);
                const uintptr_t parts = showParts ? EnsureWorkbenchParts(s, e.partsLook, pPos, pRot) : BpObjectOf(r.partsSid);
                if (parts && !showParts && r.partsShown) { NetSetAllMeshesVisible(parts, false); r.partsShown = false; r.partsMaskSet = false; }
                if (parts && showParts) {
                    uint32_t mask = e.partsMeshMask;
                    uint32_t ourBits = 0;
                    int ourCount = 0;
                    if ((!r.partsMaskSet || mask != r.partsMask) && NetGetMeshShownBits(parts, &ourBits, &ourCount) && ourCount == e.partsMeshCount) {
                        NetSetAllMeshesVisible(parts, false);
                        if (mask) NetSetAllMeshesVisible(parts, true, &mask);
                        r.partsMask = e.partsMeshMask; r.partsMaskSet = true; r.partsShown = true;
                    }
                    coop::backpack::BackpackFollow(r.partsPos, r.partsRot, pPos, pRot, dt, !r.partsPlaced);
                    r.partsPlaced = true;
                    LOCATOR::SET_OBJECT_LOCATOR(r.partsSid, MEMORY::ALLOC_BOUND_FRAME(Vector3{ r.partsPos[0], r.partsPos[1], r.partsPos[2] },
                        Quaternion{ r.partsRot[0], r.partsRot[1], r.partsRot[2], r.partsRot[3] }));
                }
                // 2c. their moving parts, as the partner's PC animates them (CoopGunPose); audiosync leaves the sounds of these objects to the partner
                {
                    const uint64_t tools = g_lwb.inBench ? 0 : DC::Call<"get-symbol">(kWbToolsVar, here);
                    g_wbMirrorSids[0] = (show && prop) ? r.propSid : 0;
                    g_wbMirrorSids[1] = (showParts && parts) ? r.partsSid : 0;
                    g_wbMirrorSids[2] = (tools && tools != ~0ull) ? tools : 0;
                    NetShowRemoteGun(s, 1, show ? prop : 0, r.propWeapon);
                    NetShowRemoteGun(s, 2, showParts ? parts : 0, r.partsLook);
                }
                // 3. the copy's own weapon goes while the table one is in its hands (the bench set-visible 0's the real one);
                // re-sent every 0.25 s: a weapon re-give (bench weapon swap) shows the copy's new weapon again
                if (show && prop && r.puppetSid && ENTITY::DOES_EXIST(r.puppetSid)) {
                    if (g_clock >= r.nextHide) {
                        DC::Call<"npc-set-weapon-visible">(r.puppetSid, 0ull);
                        r.copyWpnHidden = true;
                        r.nextHide = g_clock + 0.25f;
                    }
                }
                else if (r.copyWpnHidden) {
                    if (r.puppetSid && ENTITY::DOES_EXIST(r.puppetSid)) DC::Call<"npc-set-weapon-visible">(r.puppetSid, 1ull);
                    r.copyWpnHidden = false;
                }
            }
        }
    }

    void OnPartnerWorkbench(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        EnsureEquipmentRoute();
        if (senderSlot >= kMaxNetPlayers || !net::session::IsConnected() || !data || size < sizeof(CoopWorkbenchEvent)) return;
        CoopWorkbenchEvent e{};
        memcpy(&e, data, sizeof e);
        if (!coop::backpack::WorkbenchPacketOk(size, e)) {
            static int s_bad = 0;
            if (++s_bad <= 3) TO1_LOG("[workbench] slot %u: bad workbench packet dropped (%u bytes)\n", senderSlot, size);
            return;
        }
        NetPlayer& p = NetPlayers::BySlot(senderSlot);
        auto& order = g_wbOrder[senderSlot];
        if (order.valid && !coop::StatusSeqNewer(e.seq, order.seq)) return;
        order = { e.seq, true };
        ApplyPartnerWorkbench(senderSlot, (p.IsActiveRemote() && p.spawned) ? p.npcSid : 0, e);
    }

    // ------------------------------------------------------------------ synced flamethrower
    // The flamethrower (ProcessWeaponFlamethrower) fires continuously: its fire loop sound, muzzle / stream fx and pilot
    // light come from the weapon process; its damage only from the flame balls it emits for a PlayerBase holder (exe+114E7A0
    // from continuous-fire Update exe+11913B0). kept it off the wire (npc-fire-weapon on a copy crashed in exe+117EFA2;
    // now guarded, net::hooks::AimFrameGuardInstalled). Now the shooter sends NEVT_COOP_FLAME (20 Hz while it fires or its
    // balls fly, plus a stop event) and the partner's PC
    //  1. runs npc-fire-weapon on the copy EVERY frame while the shooter fires (a frame without vFire = the weapon's own
    //     stop): native fire loop (FireCore SoundInitAttached mode 2, handle weapon +0xBA8, soft-stopped by vUpdate after fire
    //     ends), NPC muzzle / stream fx, no damage (an NPC holder emits no balls). Copy weapon +0xD16 = 1 (the continuous
    //     fire's "no ammo" flag, written 0 by Start exe+118FB10): the copy never drains its clip or refreshes our ammo HUD
    //     (exe+100FCB0);
    //  2. draws the shooter's flame balls with the game's own ball fx, moved each frame along their velocity, ended when the
    //     shooter's alive mask drops them or after kFlBallLife.
    // Burning targets and fire pools stay with their owner's AI / damage.
    namespace {
        constexpr StringId64 kFlBallFx = 0x32392DA3FECA3131ull;   // flamethrower art fx def +0xC0 / +0xC8: one per flame ball
        constexpr float kFlSendInterval = 1.0f / 20.0f;
        constexpr float kFlFireTimeout = 0.3f;                     // no event this long = the shooter stopped (lost stop event)
        constexpr float kFlBallLife = 0.5f;                        // the shooter's balls live ~0.4 s (29 max, ~71 per s)
        constexpr int   kFlBallStride = 2;                         // every 2nd ball travels: the fx overlap
        constexpr int   kFlMaxLiveBalls = 32;
        constexpr uint32_t kFlSenderMaxBalls = 64;                 // FlameBalls holds 29 (0x1D): more = not that object

        struct FlBall { uint64_t fx = 0; float pos[3] = {}, vel[3] = {}, born = 0.0f; uint8_t id = 0; bool used = false; bool stopped = false, hitPending = false; };   // stopped / hitPending
        struct RemoteFlame {
            bool       firing = false, haveSeq = false, warned = false;
            uint8_t    lastSeq = 0;
            float      lastRx = 0.0f;
            float      lastFiring = -1.f;
            StringId64 puppetSid = 0;
            FlBall     balls[kFlMaxLiveBalls];
        };
        struct FlSend { bool wasActive = false, haveSerial = false; int32_t lastSerial = 0; uint8_t seq = 0; };
        RemoteFlame g_rfl[kMaxNetPlayers];
        FlSend      g_fls;
        bool  g_flRunning = false;
        float g_flNextSend = 0.0f;
        // flame ball world hits (FlameBalls collision exe+114F830: the ball is parked at the hit point with vel 0, its fx gets
        // vector param kFlHitNormalParam = the hit normal via exe+1B5E240 (= dc set-effect-vector) and, on the next FlameBalls_Tick
        // exe+1150630, float param kFlHitParam = 1 via exe+1B5BD30 (= dc set-effect-float)). Sent once per ball as a vel-0 entry.
        constexpr uint64_t kFlHitNormalParam = 0x75AD60A653D3DE18ull, kFlHitParam = 0xCBDC12E3BB09943Bull;
        struct FlHits { int32_t s[32] = {}; int n = 0; };
        FlHits g_flHits;
        bool FlHitSent(int32_t s) { for (int i = 0; i < g_flHits.n && i < 32; ++i) if (g_flHits.s[i] == s) return true; return false; }
        void FlNoteHit(int32_t s) { g_flHits.s[g_flHits.n++ % 32] = s; if (g_flHits.n >= 64) g_flHits.n = 32; }
        // ground flames (see TickGroundFlameSend)
        constexpr uint32_t kFgCountRva = 0x3D4C3E0, kFgRecsRva = 0x3D4C3E8, kFgRecSize = 0x90, kFgMaxRecs = 64;
        constexpr double kFgTicksPerSec = 1.2884902e12;            // game clock ticks per second (add-flame: duration * this)
        constexpr float kFgAfterFire = 2.5f;                       // balls in the air / landing after the trigger is let go
        struct FgSend { uint32_t epoch = 0; uint64_t seen[128] = {}; int n = 0; float lastActive = -100.0f; int logs = 0; };
        FgSend g_fgs;
        bool FgSeen(uint64_t k) { for (int i = 0; i < g_fgs.n && i < 128; ++i) if (g_fgs.seen[i] == k) return true; return false; }
        void FgNoteSeen(uint64_t k) { g_fgs.seen[g_fgs.n++ % 128] = k; if (g_fgs.n >= 256) g_fgs.n = 128; }
        int64_t FgNow()                                            // add-flame's clock: GetSubsystem(1, 0) +0xE8
        {
            __try {
                const uintptr_t sub = GameFn<uintptr_t(__fastcall*)(int, int)>(0x1270A80)(1, 0);
                return sub ? Rd<int64_t>(sub + 0xE8) : 0;   // Rd, clang's __try covers calls only (safe-mem.hpp)
            }
            __except (EXCEPTION_EXECUTE_HANDLER) { return 0; }
        }
        bool FgPos(uintptr_t rec, float* out4)                     // Flame_GetPos exe+399AC0(record, out) -> x, y, z, radius
        {
            __try { GameFn<float*(__fastcall*)(uintptr_t, float*)>(0x399AC0)(rec, out4); return true; }
            __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
        }
        bool FgDefKnown(uint64_t def)                              // add-flame int3s on a def exe+1357750 does not know (exe+3990B0)
        {
            __try { return GameFn<uintptr_t(__fastcall*)(uint64_t)>(0x1357750)(def) != 0; }
            __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
        }

        bool FlFinite3(const float v[3]) { return SaneNumber(v[0]) && SaneNumber(v[1]) && SaneNumber(v[2]); }

        // +Z (the fx's forward) turned onto v
        Quaternion FlLookRot(const float v[3])
        {
            const float len = std::sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2]);
            if (!(len > 1e-3f)) return { 0.0f, 0.0f, 0.0f, 1.0f };
            const float dx = v[0] / len, dy = v[1] / len, w = 1.0f + v[2] / len;
            if (w < 1e-4f) return { 1.0f, 0.0f, 0.0f, 0.0f };
            const float n = std::sqrt(dx * dx + dy * dy + w * w);
            return { -dy / n, dx / n, 0.0f, w / n };
        }

        // the copy's held weapon when it is a flamethrower (its fx are then loaded on this PC), else 0
        uintptr_t FlCopyFlamethrower(StringId64 puppet)
        {
            const uintptr_t copy = BpObjectOf(puppet);
            return (copy && net::engine::GetCharacterWeaponIdGuarded(copy) == coop::kFlamethrowerSid)
                ? net::engine::GetCharacterWeaponGuarded(copy) : 0;
        }

        void KillFlBall(FlBall& b)
        {
            if (b.used && b.fx && b.fx != ~0ull) DC::Call<"kill-particles">(b.fx, 0ull);   // 0: fade out, not cut
            b = FlBall{};
        }

        // the sender's ball hit the world: ours stops there and its fx gets the same two params as the native ball
        // (kFlHitParam on the next TickFlame). shortcut: the hit normal is not on the wire (the sender's ball record does not keep
        // it): straight up, right for ground fire; send it if wall / ceiling hits look wrong.
        void FlBallImpact(FlBall& b, const float origin[3], const CoopFlameBall& in)
        {
            for (int k = 0; k < 3; ++k) b.pos[k] = origin[k] + 0.01f * in.pos[k];
            b.stopped = true;
            if (!b.fx || b.fx == ~0ull) return;
            const uint64_t frame = MEMORY::ALLOC_BOUND_FRAME(Vector3{ b.pos[0], b.pos[1], b.pos[2] }, FlLookRot(b.vel));
            if (frame) DC::Call<"set-effect-bound-frame">(b.fx, frame);
            DC::Call<"set-effect-vector">(b.fx, kFlHitNormalParam, MEMORY::ALLOC_VECTOR(Vector3{ 0.0f, 1.0f, 0.0f }));
            b.hitPending = true;
        }

        void CloseRemoteFlame(int slot, const char* why)
        {
            RemoteFlame& r = g_rfl[slot];
            for (FlBall& b : r.balls) KillFlBall(b);
            r = RemoteFlame{};
        }

        // the receiver of one NEVT_COOP_FLAME; TickFlame fires the copy / moves the balls
        void ApplyPartnerFlame(int slot, StringId64 puppetSid, const CoopFlameEvent& e)
        {
            RemoteFlame& r = g_rfl[slot];
            if (r.haveSeq && static_cast<int8_t>(static_cast<uint8_t>(e.seq - r.lastSeq)) <= 0) return;   // a late resend
            r.haveSeq = true;
            r.lastSeq = e.seq;
            r.lastRx = g_clock;
            r.puppetSid = puppetSid;
            const bool firing = (e.flags & kFlameFiring) != 0;
            r.firing = firing;
            if (firing) r.lastFiring = g_clock;
            const uint8_t newest = e.newest;
            const uint32_t alive = e.alive;
            for (FlBall& b : r.balls) if (b.used && !CoopFlameBallAlive(newest, alive, b.id)) KillFlBall(b);
            float origin[3];
            memcpy(origin, e.origin, sizeof origin);             // aligned copy (the packet struct is packed)
            if (!FlFinite3(origin) || !FlCopyFlamethrower(puppetSid)) return;
            const int n = e.count < kCoopFlameMaxBalls ? e.count : kCoopFlameMaxBalls;
            for (int i = 0; i < n; ++i) {
                const CoopFlameBall in = e.balls[i];
                if (!CoopFlameBallAlive(newest, alive, in.id)) continue;
                FlBall* dst = nullptr;
                FlBall* dup = nullptr;                          // was a bool
                for (FlBall& b : r.balls) {
                    if (b.used && b.id == in.id) { dup = &b; break; }
                    if (!b.used && !dst) dst = &b;
                }
                if (dup) {                                      // a ball we draw hit the world on the sender
                    if (CoopFlameBallStopped(in) && !dup->stopped) FlBallImpact(*dup, origin, in);
                    continue;
                }
                if (!dst) {                                     // full: the oldest ball goes
                    dst = &r.balls[0];
                    for (FlBall& b : r.balls) if (b.born < dst->born) dst = &b;
                    KillFlBall(*dst);
                }
                FlBall& b = *dst;
                for (int k = 0; k < 3; ++k) { b.pos[k] = origin[k] + 0.01f * in.pos[k]; b.vel[k] = static_cast<float>(in.vel[k]); }
                b.id = in.id;
                b.born = g_clock;
                b.used = true;
                // the native emitter's own particle group (exe+114E7A0 -> ParticleMgr_Spawn exe+1B5EB70, which int3s on a
                // non-finite frame: pos is finite here, vel is int8)
                const uint64_t frame = MEMORY::ALLOC_BOUND_FRAME(Vector3{ b.pos[0], b.pos[1], b.pos[2] }, FlLookRot(b.vel));
                b.fx = frame ? DC::Call<"spawn-particles-at-bound-frame">(kFlBallFx, frame, 0ull) : 0;
                if (CoopFlameBallStopped(in)) FlBallImpact(b, origin, in);   // born and stopped between two events
            }
        }

        void TickFlameSend()
        {
            const uintptr_t w = net::engine::GetPlayerWeapon(NetPlayers::LocalPtr());
            const bool flamer = w && Rd<uint64_t>(w + 0x840) == coop::kFlamethrowerSid;
            const bool firing = flamer && Rd<uint64_t>(w + 0xD30) != 0;
            static uint8_t s_raw[kFlSenderMaxBalls * 0x90];     // game thread only
            const uintptr_t fb = flamer ? Rd<uintptr_t>(w + 0xD28) : 0;
            const uintptr_t arr = fb ? Rd<uintptr_t>(fb) : 0;
            uint32_t n = arr ? Rd<uint32_t>(fb + 8) : 0;
            if (n > kFlSenderMaxBalls || (n && !SafeRW(arr, s_raw, n * 0x90, false))) n = 0;
            auto serialOf = [](const uint8_t* b) { int32_t s; memcpy(&s, b + 0x48, sizeof s); return s; };
            int32_t newest = 0;
            for (uint32_t i = 0; i < n; ++i) {
                const int32_t s = serialOf(s_raw + i * 0x90);
                if (i == 0 || s - newest > 0) newest = s;
            }
            CoopFlameEvent ev{};
            if (firing) ev.flags |= kFlameFiring;
            if (n) {
                // first burst, or FlameBalls reset its counter (exe+1150620): every live ball is new
                if (!g_fls.haveSerial || newest - g_fls.lastSerial < 0 || newest - g_fls.lastSerial > 4096) { g_fls.lastSerial = newest - 32; g_flHits = FlHits{}; }
                ev.newest = static_cast<uint8_t>(newest);
                int count = 0;
                float origin[3] = {};
                for (uint32_t i = 0; i < n; ++i) {
                    const uint8_t* b = s_raw + i * 0x90;
                    const int32_t s = serialOf(b);
                    const int32_t age = newest - s;
                    if (age >= 0 && age < 32) ev.alive |= 1u << age;
                    if ((s % kFlBallStride) != 0 || count >= kCoopFlameMaxBalls) continue;   // old serials may carry a hit
                    float p[3], v[3];
                    memcpy(p, b, sizeof p);
                    memcpy(v, b + 0x10, sizeof v);
                    if (!FlFinite3(p) || !FlFinite3(v)) continue;
                    const bool hit = v[0] == 0.0f && v[1] == 0.0f && v[2] == 0.0f;   // only the world hit zeroes it
                    if (s - g_fls.lastSerial <= 0 && (!hit || FlHitSent(s))) continue;   // sent before: once more at its hit
                    if (hit) FlNoteHit(s);
                    if (count == 0) memcpy(origin, p, sizeof origin);
                    CoopFlameBall& o = ev.balls[count++];
                    o.id = static_cast<uint8_t>(s);
                    for (int k = 0; k < 3; ++k) { o.pos[k] = CoopFlameCm(p[k] - origin[k]); o.vel[k] = CoopFlameMps(v[k]); }
                }
                memcpy(ev.origin, origin, sizeof ev.origin);
                ev.count = static_cast<uint8_t>(count);
                g_fls.lastSerial = newest;
                g_fls.haveSerial = true;
            }
            const bool active = firing || n != 0;
            if (!active && !g_fls.wasActive) return;            // nothing on the wire while the flamethrower rests
            g_fls.wasActive = active;
            ev.seq = ++g_fls.seq;
            net::session::SendEventRaw(NEVT_COOP_FLAME, &ev, static_cast<uint8_t>(CoopFlameWireSize(ev.count)));
        }

        // the receiver of NEVT_COOP_FLAME_GROUND: each flame added here owned by the partner's copy,
        // so enemies our AI runs burn in it as in the partner's world, follower copies and the puppet get 0 (net-hooks hk_PostAttack)
        // and our player only with friendly fire on (net-hooks SkipPartnerFireOnUs). Never sent back: TickGroundFlameSend skips
        // flames a copy owns. shortcut: a late resent event adds its flames with the seconds left at sending (they outlast the
        // sender's by the delay); carry a send time if a log shows long resends.
        void ApplyPartnerGroundFlames(StringId64 puppetSid, const CoopGroundFlameEvent& e)
        {
            static int s_logs = 0;
            if (!puppetSid || !BpObjectOf(puppetSid)) {
                if (++s_logs <= 10) TO1_LOG("[flamethrower] %u partner ground flame(s) dropped: its copy is not here\n", e.count);
                return;
            }
            for (int i = 0; i < e.count && i < kCoopGroundFlameMax; ++i) {
                const CoopGroundFlame f = e.flame[i];
                if (!CoopGroundFlameOk(f)) continue;
                if (!FgDefKnown(f.def)) {
                    if (++s_logs <= 10) TO1_LOG("[flamethrower] partner flame def %016llX not loaded here: skipped\n", static_cast<unsigned long long>(f.def));
                    continue;
                }
                const uint64_t frame = MEMORY::ALLOC_BOUND_FRAME(Vector3{ f.pos[0], f.pos[1], f.pos[2] }, Quaternion{ 0.0f, 0.0f, 0.0f, 1.0f });
                if (!frame) continue;
                DC::Call<"add-flame">(frame, f.def, 0.01f * static_cast<float>(f.lifeCs), puppetSid, static_cast<uint64_t>(f.arg));
            }
        }

        // lasting ground flames OUR flamethrower left. Flames live only in FlameMgr exe+3D49FE0 (64 records x 0x90, count
        // exe+3D4C3E0, record pointer exe+3D4C3E8), written only by dc add-flame exe+3990B0 / add-flame-by-radius exe+3993E0; the
        // fx-event handler ss-fx-funcs 5B44E8BAB21D7B65 adds 14 s ones. Which fx sends its events is not provable statically (no
        // reference in the exe or any DC / particle data scanned), so the records decide at run time: a record not seen before,
        // owned by our player / its weapon (ownerless: only with no partner flame about), 10..14.5 s left, while our flamethrower
        // fired within kFgAfterFire, goes to the partner (def, seconds left, 5th argument, position). None = nothing is sent.
        void TickGroundFlameSend()
        {
            const uint32_t epoch = enemies::EncounterEpoch();
            if (epoch != g_fgs.epoch) {
                g_fgs = FgSend{};
                g_fgs.epoch = epoch;
            }
            if (g_fls.wasActive) g_fgs.lastActive = g_clock;
            if (g_clock - g_fgs.lastActive > kFgAfterFire) return;
            const uintptr_t local = NetPlayers::LocalPtr();
            const uintptr_t recs = Rd<uintptr_t>(g_base + kFgRecsRva);
            const uint32_t n = Rd<uint32_t>(g_base + kFgCountRva);
            const int64_t now = FgNow();
            if (!local || !recs || n > kFgMaxRecs || !now) return;
            const uintptr_t wpn = net::engine::GetPlayerWeapon(local);
            bool partnerNear = false;
            for (const RemoteFlame& r : g_rfl) partnerNear = partnerNear || (r.haveSeq && g_clock - r.lastRx < 2.0f);
            CoopGroundFlameEvent ev{};
            ev.encEpoch = epoch;
            for (uint32_t i = 0; i < n && ev.count < kCoopGroundFlameMax; ++i) {
                const uintptr_t rec = recs + i * kFgRecSize;
                uint8_t raw[kFgRecSize];
                if (!SafeRW(rec, raw, sizeof raw, false)) continue;
                int64_t expiry; uint64_t ref, def; uint32_t pid, arg;
                memcpy(&expiry, raw + 0x58, 8); memcpy(&ref, raw + 0x68, 8); memcpy(&pid, raw + 0x70, 4); memcpy(&arg, raw + 0x78, 4); memcpy(&def, raw + 0x80, 8);
                alignas(16) float pos[4] = {};
                if (!FgPos(rec, pos) || !FlFinite3(pos)) continue;
                // Several records can share the same definition and expiry on one firing frame.
                uint64_t key = static_cast<uint64_t>(expiry) ^ def;
                for (int axis = 0; axis < 3; ++axis) {
                    uint32_t bits;
                    memcpy(&bits, &pos[axis], sizeof bits);
                    key = (key ^ bits) * 1099511628211ull;
                }
                if (FgSeen(key)) continue;
                FgNoteSeen(key);
                const uintptr_t proc = ref ? Rd<uintptr_t>(ref + 8) : 0;   // handle {ref, pid}: ref +8 = the process, +0x94 its pid
                const bool live = proc && Rd<uint32_t>(proc + 0x94) == pid;
                const uint8_t owner = !ref ? 0 : (live && proc == local) ? 1 : (live && wpn && proc == wpn) ? 2 : 3;
                const float left = static_cast<float>(static_cast<double>(expiry - now) / kFgTicksPerSec);
                if (!coop::GroundFlameSendable(left, owner, partnerNear)) continue;
                CoopGroundFlame& f = ev.flame[ev.count++];
                f.pos[0] = pos[0];
                f.pos[1] = pos[1];
                f.pos[2] = pos[2];
                f.def = def;
                f.arg = arg;
                f.lifeCs = static_cast<uint16_t>(left * 100.0f);
            }
            if (!ev.count) return;
            net::session::SendEventRaw(NEVT_COOP_FLAME_GROUND, &ev, static_cast<uint8_t>(CoopGroundFlameWireSize(ev.count)));
        }

        // A rapid rejoin can reuse a slot without a disconnected game tick.
        // Clear the previous copy before taking the first new packet, including
        // packets delivered before TickBackpack runs.
        void EnsureEquipmentRoute()
        {
            static uint64_t lastRoute = 0;
            if (!net::session::IsConnected()) return;
            const auto route = net::session::ConnectionGeneration();
            if (route == lastRoute) return;
            lastRoute = route;
            if (!g_bpConnected && !g_wbRunning && !g_flRunning) return;
            for (int slot = 0; slot < kMaxNetPlayers; ++slot) {
                CloseRemoteBackpack(slot, true, "connection changed");
                KillHolsterProps(g_rhol[slot]);
                g_rhol[slot] = {};
                CloseRemoteWorkbench(slot, "connection changed");
                g_wbOrder[slot] = {};
                CloseRemoteFlame(slot, "connection changed");
            }
            memset(g_pwl, 0, sizeof g_pwl);
            NetStopLocalBackpack();
            g_bpConnected = false;
            g_lwb = LocalWorkbench{};
            g_wbNextRead = g_flNextSend = 0.0f;
            g_fls = FlSend{};
            g_flHits = FlHits{};
            g_fgs = FgSend{};
            memset(g_wbMirrorSids, 0, sizeof g_wbMirrorSids);
            const uint64_t none[3]{};
            coop::audio::SetWorkbenchObjects(0, none, none);
        }

        void TickFlame()
        {
            const bool connected = net::session::IsRunning() && net::session::IsConnected();
            if (!connected) {
                if (g_flRunning) {
                    g_flRunning = false;
                    for (int s = 0; s < kMaxNetPlayers; ++s) CloseRemoteFlame(s, "session ended");
                    g_fls = FlSend{};
                    g_flHits = FlHits{};
                    g_fgs = FgSend{};
                }
                return;
            }
            g_flRunning = true;
            if (g_clock >= g_flNextSend) {
                g_flNextSend = g_clock + kFlSendInterval;
                TickFlameSend();
                TickGroundFlameSend();
            }
            const bool guard = net::hooks::AimFrameGuardInstalled();
            static float s_last = 0.0f;
            const float held = LosClockStopped() ? g_clock - s_last : 0.0f;   // the game stands still, g_clock does not
            s_last = g_clock;
            for (int s = 0; s < kMaxNetPlayers; ++s) {
                RemoteFlame& r = g_rfl[s];
                if (!r.haveSeq) continue;
                if (g_clock - r.lastRx > 1.5f) { CloseRemoteFlame(s, "no packet for 1.5 s"); continue; }
                const uintptr_t wpn = FlCopyFlamethrower(r.puppetSid);
                // 1. the copy fires while the shooter does
                if (r.firing && g_clock - r.lastRx < kFlFireTimeout && wpn) {
                    if (guard) {
                        Wr<uint8_t>(wpn + 0xD16, 1);            // a burst already running
                        DC::Call<"npc-fire-weapon">(r.puppetSid, 0ull, 0ull);
                        Wr<uint8_t>(wpn + 0xD16, 1);            // a new burst: Start just wrote its 0 (Update waits 0.2 s first)
                    }
                    else if (!r.warned) {
                        r.warned = true;
                        TO1_LOG("[flamethrower] a hook is missing: the partner's copy shows no flames\n");
                    }
                }
                // 2. the balls fly on
                for (FlBall& b : r.balls) {
                    if (!b.used) continue;
                    if (held > 0.0f) { b.born += held; continue; }
                    const float age = g_clock - b.born;
                    if (!wpn || age > kFlBallLife) { KillFlBall(b); continue; }
                    if (!b.fx || b.fx == ~0ull) continue;
                    if (b.hitPending) { b.hitPending = false; DC::Call<"set-effect-float">(b.fx, kFlHitParam, 1.0f); }
                    if (b.stopped) continue;                    // parked at its hit point
                    const uint64_t frame = MEMORY::ALLOC_BOUND_FRAME(Vector3{ b.pos[0] + b.vel[0] * age, b.pos[1] + b.vel[1] * age,
                        b.pos[2] + b.vel[2] * age }, FlLookRot(b.vel));
                    if (frame) DC::Call<"set-effect-bound-frame">(b.fx, frame);
                }
            }
        }
    }

    // flame impacts can trail the stop packet (142 ms in the live log).
    // Only positive firing packets extend this window, never idle ball updates.
    bool PartnerFlameRecent(uint8_t senderSlot)
    {
        if (senderSlot >= kMaxNetPlayers) return false;
        const RemoteFlame& r = g_rfl[senderSlot];
        return r.haveSeq && r.lastFiring >= 0.f && g_clock >= r.lastFiring
            && g_clock - r.lastFiring < kFlFireTimeout;
    }

    void OnPartnerFlame(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        EnsureEquipmentRoute();
        if (senderSlot >= kMaxNetPlayers || !net::session::IsConnected() || !data || size < CoopFlameWireSize(0)) return;
        CoopFlameEvent e{};
        memcpy(&e, data, size < sizeof e ? size : sizeof e);
        if (e.count > kCoopFlameMaxBalls || size < CoopFlameWireSize(e.count)) {
            static int s_bad = 0;
            if (++s_bad <= 3) TO1_LOG("[flamethrower] slot %u: bad flame packet dropped (%u bytes, %u balls)\n", senderSlot, size, e.count);
            return;
        }
        NetPlayer& p = NetPlayers::BySlot(senderSlot);
        ApplyPartnerFlame(senderSlot, (p.IsActiveRemote() && p.spawned) ? p.npcSid : 0, e);
    }

    void OnPartnerGroundFlame(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        EnsureEquipmentRoute();
        if (senderSlot >= kMaxNetPlayers || !net::session::IsConnected() || !data || size < CoopGroundFlameWireSize(0)) return;
        CoopGroundFlameEvent e{};
        memcpy(&e, data, size < sizeof e ? size : sizeof e);
        if (!world::SameWorld(e.encEpoch, enemies::EncounterEpoch(), InNoReturn()) || (InNoReturn() && InNoReturnHub())) return;
        if (e.count > kCoopGroundFlameMax || size < CoopGroundFlameWireSize(e.count)) {
            static int s_bad = 0;
            if (++s_bad <= 3) TO1_LOG("[flamethrower] slot %u: bad ground flame packet dropped (%u bytes, %u flames)\n", senderSlot, size, e.count);
            return;
        }
        NetPlayer& p = NetPlayers::BySlot(senderSlot);
        ApplyPartnerGroundFlames((p.IsActiveRemote() && p.spawned) ? p.npcSid : 0, e);
    }

    void NoteLocalProjectileSpawn(uint64_t itemSid, uintptr_t process)
    {
        if (!process) return;
        std::lock_guard<std::mutex> lk(g_placedLock);
        if (g_placedIn.size() < 16) g_placedIn.push_back({ itemSid, process, 0.0f, 0.0f, {}, false, false });
    }

    // EmitThrownProjectile hook, an ownerless DC 'bottle (TickNoisemaker sends it on the game thread)
    void NoteOwnerlessBottle(const float* from, const float* to, const float* vel)
    {
        CoopNoisemakerEvent e{};
        if (!from || !vel || !SafeRW(reinterpret_cast<uintptr_t>(from), e.from, sizeof e.from, false)
            || !SafeRW(reinterpret_cast<uintptr_t>(vel), e.vel, sizeof e.vel, false)) return;
        if (!to || !SafeRW(reinterpret_cast<uintptr_t>(to), e.to, sizeof e.to, false))
            for (int i = 0; i < 3; ++i) e.to[i] = e.from[i] + e.vel[i] * 0.5f;
        std::lock_guard<std::mutex> lk(g_nmLock);
        if (g_nmIn.size() < 8) g_nmIn.push_back(e);
    }

    namespace {
        std::atomic<uint32_t> g_puppetShotBy[kMaxNetPlayers];
        std::atomic<uint64_t> g_puppetShotAt[kMaxNetPlayers];
        std::atomic<uint8_t>  g_puppetAttackKind[kMaxNetPlayers];
        std::atomic<uint64_t> g_puppetAttackWeapon[kMaxNetPlayers];
    }
    void NotePuppetAttackedBy(int slot, uint32_t enemyProcessId, uint8_t attackKind, uint64_t weaponSid)
    {
        if (slot < 0 || slot >= kMaxNetPlayers) return;
        g_puppetShotBy[slot].store(enemyProcessId, std::memory_order_relaxed);
        g_puppetAttackKind[slot].store(attackKind, std::memory_order_relaxed);
        g_puppetAttackWeapon[slot].store(weaponSid, std::memory_order_relaxed);
        g_puppetShotAt[slot].store(GetTickCount64(), std::memory_order_relaxed);
    }

    void NotePuppetShotBy(int slot, uint32_t enemyProcessId)
    {
        if (slot < 0 || slot >= kMaxNetPlayers) return;
        // If hk_MeleeHit already captured a fresher weapon/kind for this exact hit, keep it.
        const uint64_t now = GetTickCount64();
        const uint64_t prevAt = g_puppetShotAt[slot].load(std::memory_order_relaxed);
        if (now - prevAt < 50 && g_puppetShotBy[slot].load(std::memory_order_relaxed) == enemyProcessId)
            return;
        NotePuppetAttackedBy(slot, enemyProcessId, 0, 0);
    }

    void OnPuppetDamaged(int ownerSlot, float amount)
    {
        if (ownerSlot < 0 || ownerSlot >= kMaxNetPlayers || !(amount > 0.0f) || amount > 1.0e5f) return;
        { const uint32_t ep = coop::enemies::EncounterEpoch();   // the partner is dead in No Return
          if (ep && (g_nrDiedApplied == ep || g_nrDiedPending == ep)) return; }
        // Not passed on: burn ticks (< 1) -- with thrown items synced, the same fire burns the
        // partner in their own game already -- and death-zone / scripted kills (>= 500) on the
        // copy, which only means the copy stood somewhere it should not. (Both used to flood
        // the event channel: 1,435 burn ticks in 25 s in one test.)
        if (amount < 1.0f || amount >= 500.0f) {
            static std::atomic<ULONGLONG> s_nextNote{0};
            static std::atomic<long> s_skipped{0};
            ++s_skipped;
            if (GetTickCount64() >= s_nextNote) {
                s_nextNote = GetTickCount64() + 5000;
                TO1_LOG("[damage] damage %.1f to the partner's copy was not passed on (fire tick or fall; %ld so far)\n", amount, s_skipped.load());
            }
            return;
        }
        CoopHurtEvent e{ coop::enemies::EncounterEpoch(), amount, 0, 0, 0xFF };
        // an enemy bullet or melee hit landed on the puppet just now -> name enemy, weapon, and attackKind
        if (GetTickCount64() - g_puppetShotAt[ownerSlot].load(std::memory_order_relaxed) < 300) {
            e.attacker = coop::enemies::EnemyByProcessId(g_puppetShotBy[ownerSlot].load(std::memory_order_relaxed));
            e.weapon = g_puppetAttackWeapon[ownerSlot].load(std::memory_order_relaxed);
            e.attackKind = g_puppetAttackKind[ownerSlot].load(std::memory_order_relaxed);
        }
        const downed::State his = downed::PartnerState();
        if (his == downed::State::Down || his == downed::State::Dead) return;   // nothing hurts him any more
        if (NetPlayers::BySlot(ownerSlot).SecondsSinceLastPacket(net::session::Now()) > 1.0f) return;   // a dead line: seconds of hits would land on him at once when it is back
        net::session::SendEvent(NEVT_COOP_HURT, e, static_cast<uint8_t>(ownerSlot));   // the event ring is thread safe
        TO1_LOG("[damage] the partner's copy was hit here for %.1f (kind %u, weapon %016llX, attacker %016llX) - sent to them\n",
            amount, static_cast<unsigned>(e.attackKind),
            static_cast<unsigned long long>(e.weapon), static_cast<unsigned long long>(e.attacker));
    }

    namespace {
        // seconds since our player's last evade (L1 dodge), as dc net-get-net-character-time-since-evade
        // (exe+9B5730) computes it: ([[player+0xD0]+0x10] - [player+0xBE18]) * 7.7610216e-13. -1 = unknown / never.
        float LocalTimeSinceEvadeSec()
        {
            const uintptr_t player = static_cast<uintptr_t>(DcManager::LookupObject(SID("player")));
            if (!San(player)) return -1.0f;
            const uintptr_t clk = Rd<uintptr_t>(player + 0xD0);
            if (!San(clk)) return -1.0f;
            const int64_t nowTicks = Rd<int64_t>(clk + 0x10);
            const int64_t evadeTicks = Rd<int64_t>(player + 0xBE18);
            if (evadeTicks == 0 || nowTicks < evadeTicks) return -1.0f;
            return static_cast<float>(nowTicks - evadeTicks) * 7.7610216e-13f;
        }

        // the scales the engine's own path puts on a hit on our player: the difficulty's bullet / melee factors as
        // Player_ProcessAttackDamage exe+B74650 reads them (exe+B74D84: settings getter exe+388560 on exe+3D48680, +0x20 / +0x24) and
        // our health's scales (Health_ApplyDamage exe+1FEB9A0: x +0xB0 x +0x154, health = [player+0x610]). 1 when unreadable.
        void ReadPlayerHurtScales(uintptr_t me, float& bullet, float& melee, float& health)
        {
            using SettingsFn = uintptr_t(__fastcall*)(uintptr_t);
            bullet = melee = health = 1.0f;
            uintptr_t s = 0;
            __try { s = reinterpret_cast<SettingsFn>(g_base + 0x388560)(g_base + 0x3D48680); }   // a CALL into the engine
            __except (EXCEPTION_EXECUTE_HANDLER) { s = 0; }
            if (San(s)) { bullet = Rd<float>(s + 0x20); melee = Rd<float>(s + 0x24); }
            if (const uintptr_t comp = ReadPtr(me + 0x610)) health = Rd<float>(comp + 0xB0) * Rd<float>(comp + 0x154);
        }

        // Through the engine's own damage path (hit reaction, death when it runs out), matching the
        // enemy's attack kind (bullet vs melee) and weapon SID when known, credited to that enemy here
        // when it exists so the directional hit indicator points at it.
        void ApplyHurt(float amount, int senderSlot, const char* why, StringId64 attackerSid = 0,
                       StringId64 weaponSid = 0, uint8_t attackKind = 0xFF)
        {
            const uintptr_t me = static_cast<uintptr_t>(DcManager::LookupObject(SID("player")));
            if (!me) return;
            if (DcTrue(DC::Call<"player-already-dead?">()) || RunEnds() || coop::enemies::EncounterDecided()) return;   // no relayed hit on a dead player, after the run or once either of us has won
            if (downed::SelfState() == downed::State::Down) return;   // sent before he knew
            // M3.76: throttle non-lethal hit reactions (600 ms for melee, 1800 ms for bullets)
            // so bullet bursts don't stunlock while melee hits stagger responsively.
            const uint64_t reactCooldownMs = hurtguard::HurtReactCooldownMs(attackKind);
            static uint64_t lastReactByKind[2]{};
            auto& s_lastReact = lastReactByKind[attackKind == 1];
            const uint64_t now = GetTickCount64();
            const int h = PLAYER::GET_HEALTH();
            // a straight health write skips the engine's difficulty factor and health scales (it took the raw copy damage:
            // half a native hit's worth at a 2x setting); a FireAttack gets them from the engine, a blast / melee one pre-scaled to its kind
            float bulletMul = 1.0f, meleeMul = 1.0f, healthMul = 1.0f;
            ReadPlayerHurtScales(me, bulletMul, meleeMul, healthMul);
            const int hit = static_cast<int>(coop::RelayHurtNative(amount, attackKind, bulletMul, meleeMul, healthMul) + 0.5f);
            const float fireAmt = coop::RelayHurtFireAmount(amount, attackKind, bulletMul, meleeMul);
            const bool lethal = h - hit <= 0;
            if (!lethal && s_lastReact && now - s_lastReact < reactCooldownMs) {
                PLAYER::SET_HEALTH(h - hit);
                downed::NoteHurt();
                TO1_LOG("[damage] hit for %.1f on the partner's screen -> %d health taken, no flinch (kind %u, last %.1f s ago)%s\n",
                    amount, hit, static_cast<unsigned>(attackKind), (now - s_lastReact) / 1000.0f, why);
                return;
            }
            const uintptr_t attackerObj = (attackerSid && ENTITY::DOES_EXIST(attackerSid))
                ? static_cast<uintptr_t>(DcManager::LookupObject(attackerSid)) : 0;
            const bool fromEnemy = attackerObj && attackerObj != me;
            const uintptr_t srcObj = fromEnemy ? attackerObj : me;
            const uint64_t fallbackWpn = SID("pistol-beretta");
            const uint64_t useWeapon = weaponSid ? weaponSid : fallbackWpn;
            const bool tryMelee = (attackKind == 1);
            // the dispatch's return is not "accepted" (net-engine.cpp): a health drop also counts as landed,
            // so retries below can never apply the same hit twice. Downed by it counts too: 1 health may be no drop
            const auto landed = [h] { return PLAYER::GET_HEALTH() < h || downed::SelfState() == downed::State::Down; };
            bool ok = false;
            bool usedMelee = false;
            bool retried = false;
            if (tryMelee) {
                ok = net::engine::FireAttackEx(me, srcObj, srcObj, useWeapon, amount, 1) || landed();
                usedMelee = ok;
            }
            if (!ok) {
                ok = net::engine::FireAttack(me, srcObj, useWeapon, 0, fireAmt) || landed();
            }
            if (!ok && useWeapon != fallbackWpn) {
                retried = true;
                ok = net::engine::FireAttack(me, srcObj, fallbackWpn, 0, fireAmt) || landed();
            }
            if (!ok && fromEnemy) {
                retried = true;
                ok = net::engine::FireAttack(me, me, fallbackWpn, 0, fireAmt) || landed();
            }
            if (!ok) {                                     // this write goes past the health hook: the same rule here
                const downed::HookAct act = downed::HookHit(static_cast<float>(hit), attackKind == 2, attackKind == 0);
                const int left = (std::max)(0, h - hit);
                if (act != downed::HookAct::Absorb) PLAYER::SET_HEALTH(act == downed::HookAct::Catch && left < 1 && downed::HookCatch() ? 1 : left);
            }
            else s_lastReact = now;
            TO1_LOG("[damage] hit for %.1f on the partner's screen (kind %u, weapon %016llX) -> applied %s%s%s\n",
                amount, static_cast<unsigned>(attackKind), static_cast<unsigned long long>(useWeapon),
                ok ? (usedMelee ? "as melee attack" : (fromEnemy && !retried ? "as an attack from the enemy" : "as an attack")) : "to health",
                retried ? " (fallback retry)" : "", why);
        }

        // A bullet hit our character in the host's game, where our character trails a little
        // behind. Before taking it, check that the enemy that fired has a clear line to where we
        // really are HERE (a ray from its chest to ours, resolved the next frame): behind cover
        // on our screen means no hit.
        constexpr uint64_t kLosRayMask = 6919;     // the mask barrel-check's aim ray uses
        struct PendingHurt { float amount; StringId64 attacker; StringId64 weapon; uint8_t attackKind; uint64_t ray; int frames; int sender; uint32_t epoch; uint64_t route; };
        std::vector<PendingHurt> g_pendingHurts;

        // A partner pause or encounter barrier stops jobs even when the local
        // pause menu is closed. Never submit or wait on a ray during that hold.
        bool LosClockStopped() { return g_barrierFrozen || TIME::IS_GAME_PAUSED(); }

        uint64_t KickLosRay(StringId64 enemy)
        {
            if (!enemy || !ENTITY::DOES_EXIST(enemy) || !ENTITY::DOES_EXIST(SID("player")) || LosClockStopped()) return 0;
            const uint64_t eLoc = DC::Call<"get-object-locator">(enemy);
            const uint64_t pLoc = DC::Call<"get-object-locator">(SID("player"));
            const auto offset = [](StringId64 npc, float standing) {
                return DC::Call<"character-is-prone?">(npc) == 1 ? 0.35f :
                    DC::Call<"character-is-crouched?">(npc) == 1 ? 0.9f : standing;
            };
            const uint64_t up1 = MEMORY::ALLOC_VECTOR({ 0.0f, offset(enemy, 1.45f), 0.0f });
            const uint64_t up2 = MEMORY::ALLOC_VECTOR({ 0.0f, offset(SID("player"), 1.2f), 0.0f });
            const uint64_t from = (eLoc && eLoc!=~0ull && up1 && up1!=~0ull) ? DC::Call<"offset-locator">(eLoc, up1) : 0;
            const uint64_t to = (pLoc && pLoc!=~0ull && up2 && up2!=~0ull) ? DC::Call<"offset-locator">(pLoc, up2) : 0;
            const auto ray=(from && from!=~0ull && to && to!=~0ull) ? DC::Call<"kick-raycast">(from,to,enemy,kLosRayMask) : 0;
            return ray==~0ull ? 0 : ray;
        }

        void TickPendingHurts()
        {
            if (g_pendingHurts.empty()) return;
            if (!net::session::IsConnected() || !ENTITY::DOES_EXIST(SID("player")) ||
                (InNoReturn() && InNoReturnHub())) { g_pendingHurts.clear(); return; }
            const auto epoch=coop::enemies::EncounterEpoch();
            const auto route=net::session::ConnectionGeneration();
            std::erase_if(g_pendingHurts,[epoch,route](const PendingHurt& h){ return h.epoch!=epoch || h.route!=route; });
            // a ray kicked while the game clock is stopped is never run, yet becomes readable at the first running frame and
            // wait-raycast-t then asserts pJob->IsValid() (host crash 2026-12-14). Hold the queue while stopped, re-kick every ray after.
            if (LosClockStopped()) {
                for (auto& h : g_pendingHurts) { h.ray = 0; h.frames = 0; }
                return;
            }
            for (auto& h : g_pendingHurts)
                if (!h.ray && !h.frames) h.ray = KickLosRay(h.attacker);
            for (size_t i = 0; i < g_pendingHurts.size();) {
                PendingHurt& h = g_pendingHurts[i];
                // a ray is readable exactly one frame (the previous ring); waiting on any other in-range job int3s.
                // Read it the frame it is readable (OnHurt may run after this tick, so age 2 was often already gone = always "clear shot").
                const int rs = net::engine::RayJobState(h.ray);
                if (++h.frames < 2 && rs != net::engine::kRayReadable) { ++i; continue; }               // the ray resolves next frame
                if (rs == net::engine::kRayPending && h.frames < 6) { ++i; continue; }
                bool clear = true;
                const bool readable = rs == net::engine::kRayReadable;
                const uint64_t raw = readable ? DC::Call<"wait-raycast-t">(h.ray) : 0;
                const bool pending = raw == static_cast<uint64_t>(-1);
                if (pending && h.frames < 6) { ++i; continue; }
                char why[160] = "";
                if (!readable) snprintf(why, sizeof(why), " (cover ray %s here, applied)", rs == net::engine::kRayInvalid ? "not valid" : "expired");
                if (readable && !pending && std::bit_cast<float>(static_cast<uint32_t>(raw)) >= 0.0f) {   // readable
                    // It hit something. Cover only if that is well clear of both ends: at least
                    // 1 m in front of the enemy (its own gun / arm) and at least 1.5 m before us
                    // (our body, things we are standing next to, uneven ground at our feet).
                    if (const uint64_t loc = DC::Call<"wait-raycast">(h.ray); loc && loc != ~0ull && ENTITY::DOES_EXIST(h.attacker)) {   // attacker may despawn while ray is in flight
                        const uintptr_t hpAddr = DC::Call<"get-locator-position">(loc);
                        const Transform me = LOCATOR::GET_TRANSFORM(SID("player"));
                        const Transform en = LOCATOR::GET_TRANSFORM(h.attacker);
                        if (San(hpAddr)) {
                            const Vector3 hpv = Rd<Vector3>(hpAddr);
                            auto d3 = [](float ax, float ay, float az, float bx, float by, float bz) {
                                const float x = ax - bx, y = ay - by, z = az - bz; return std::sqrt(x * x + y * y + z * z); };
                            const float fromEnemy = d3(hpv.x, hpv.y, hpv.z, en.Position.x, en.Position.y + 1.45f, en.Position.z);
                            const float toMe = d3(hpv.x, hpv.y, hpv.z, me.Position.x, me.Position.y + 1.2f, me.Position.z);
                            const float line = d3(en.Position.x, en.Position.y + 1.45f, en.Position.z, me.Position.x, me.Position.y + 1.2f, me.Position.z);
                            clear = !(fromEnemy > 1.0f && toMe > 1.5f);
                            const uint64_t obj = DC::Call<"wait-raycast-get-object">(h.ray);
                            snprintf(why, sizeof(why), " | ray hit %.1f m from the enemy, %.1f m before you (line %.1f m) at %.1f %.1f %.1f, object %llX",
                                fromEnemy, toMe, line, hpv.x, hpv.y, hpv.z, static_cast<unsigned long long>(obj));
                        }
                    }
                }
                if (clear) ApplyHurt(h.amount, h.sender, why[0] ? why : " (the enemy had a clear shot here)", h.attacker, h.weapon, h.attackKind);
                else TO1_LOG("[damage] hit for %.1f from %016llX on the partner's screen -> ignored: we are behind cover here%s\n",
                    h.amount, static_cast<unsigned long long>(h.attacker), why);
                g_pendingHurts.erase(g_pendingHurts.begin() + i);
            }
        }
    }

    void OnHurt(uint8_t senderSlot, const uint8_t* data, uint8_t size)
    {
        if (!data || size!=sizeof(CoopHurtEvent) || !net::session::IsConnected()) return;
        CoopHurtEvent e;
        memcpy(&e, data, sizeof(e));
        if (!world::SameWorld(e.encEpoch,enemies::EncounterEpoch(),InNoReturn()) || (InNoReturn() && InNoReturnHub())) return;
        if (!(e.amount > 0.0f) || e.amount > 1.0e5f) return;
        const StringId64 enemy = static_cast<StringId64>(e.attacker);
        const StringId64 weapon = static_cast<StringId64>(e.weapon);
        const uint8_t attackKind = e.attackKind;
        // in No Return the client ignores a hit from an enemy that is missing or dead here
        // (hurtguard.hpp). Host and campaign: the old rule (line check when the attacker exists).
        const bool exists = enemy && ENTITY::DOES_EXIST(enemy);
        const bool isHost = net::session::IsHost();
        const bool nrClient = !isHost && InNoReturn();
        const bool dead = nrClient && exists && (attackKind < 2 || attackKind == 0xFF) && DcTrue(DC::Call<"character-is-dead?">(enemy));   // a thrown blast / fire outlives its thrower
        const hurtguard::HurtVerdict verdict = hurtguard::DecideHurt(nrClient, isHost, enemy, exists, dead);
        if (verdict == hurtguard::HurtVerdict::IgnoreMissing || verdict == hurtguard::HurtVerdict::IgnoreDead) {
            const uint32_t epoch = coop::enemies::EncounterEpoch();
            static uint32_t s_epoch = ~0u;
            static int s_lines = 0;
            if (s_epoch != epoch) { s_epoch = epoch; s_lines = 0; }
            if (++s_lines <= 30)
                TO1_LOG("[damage] hit for %.1f from %016llX ignored: attacker %s here (encounter %u)\n", e.amount, static_cast<unsigned long long>(enemy),
                hurtguard::VerdictName(verdict), epoch);
            return;
        }
        // we dodged (L1) just before a melee hit landed on our copy in the host's game
        // (known gunshots attackKind == 0 are not dodge-graced).
        float attackerDistM = -1.0f;
        if (exists) {
            const Vector3 a = LOCATOR::GET_TRANSFORM(enemy).Position;
            const Vector3 m = LOCATOR::GET_TRANSFORM(SID("player")).Position;
            const float dx = a.x - m.x, dy = a.y - m.y, dz = a.z - m.z;
            const float d = std::sqrt(dx * dx + dy * dy + dz * dz);
            if (std::isfinite(d)) attackerDistM = d;
        }
        const float evadeSec = LocalTimeSinceEvadeSec();
        if (hurtguard::ShouldDodgeGraceHurt(isHost, exists, attackerDistM, evadeSec, 4.5f, 0.45f, attackKind, InNoReturn())) {   // host too (split authority)
            TO1_LOG("[damage] hit for %.1f from %016llX ignored: we dodged %.2f s ago (enemy %.1f m away, kind %u)\n",
                e.amount, static_cast<unsigned long long>(enemy), evadeSec, attackerDistM, static_cast<unsigned>(attackKind));
            return;
        }
        if (verdict == hurtguard::HurtVerdict::CheckLos && !hurtguard::ShouldSkipLosRayForHurt(attackKind) && g_pendingHurts.size() < 32) {
            const bool paused=LosClockStopped();
            const auto ray=paused ? 0 : KickLosRay(enemy);
            if (paused || ray) {
                g_pendingHurts.push_back({ e.amount, enemy, weapon, attackKind, ray, 0, senderSlot, coop::enemies::EncounterEpoch(), net::session::ConnectionGeneration() });
                return;
            }
        }
        ApplyHurt(e.amount, senderSlot,
            hurtguard::ShouldSkipLosRayForHurt(attackKind) ? (attackKind == 1 ? " (melee)" : " (blast / fire: no line check)")
                : (enemy ? " (no line check possible)" : ""),
            enemy, weapon, attackKind);
    }

    const char* LocalCharacterLook()
    {
        TaskId id;
        if (CurrentTask(id) && (id.day == SID("Abby Day 1") || id.day == SID("Abby Day 2") || id.day == SID("Abby Day 3")))
            return "abby";
        return "ellie";
    }

    void Notify(const char* msg, bool menuToo)
    {
        if (!msg || !msg[0]) return;
        Flash(msg);
        if (menuToo && !FramePlayerExists()) coop::mpmenu::Banner(msg);   // the overlay draws only in a game
    }

    bool CanSpawnPartner()
    {
        if (!ENTITY::DOES_EXIST(SID("player"))) return false;
        // The Hideout buddy sublevel is still streaming. Hold the retry clock so a 2-PC
        // spawn waits for c-lev-1 instead of burning the 15 s backoff.
        if (InNoReturn() && g_nrBuddyState == BuddyLoadState::Loading) return false;
        if (TIME::IS_GAME_PAUSED()) return false;
        // while the partner's look streams, poll every 0.25 s instead of the failure backoff
        const float retry = g_partnerLookWait ? 0.25f : ((g_spawnFails < 5) ? 3.0f : 15.0f);
        return (g_clock - g_lastSpawnTry) >= retry;
    }

    void OnPartnerSpawnAttempt(bool ok)
    {
        g_lastSpawnTry = g_clock;
        if (ok) g_spawnFails = 0;
        else if (!g_partnerLookWait) ++g_spawnFails;   // a look still streaming is not a failure
    }

    namespace {
        StringId64 ParseLookSidImpl(const char* look)
        {
            if (!look || !look[0]) return 0;
            if (look[0] == '#') {
                uint64_t v = 0;
                const char* p = look + 1;
                int digits = 0;
                for (; *p && digits < 16; ++p, ++digits) {
                    const char c = *p;
                    uint64_t d;
                    if (c >= '0' && c <= '9') d = static_cast<uint64_t>(c - '0');
                    else if (c >= 'A' && c <= 'F') d = static_cast<uint64_t>(c - 'A' + 10);
                    else if (c >= 'a' && c <= 'f') d = static_cast<uint64_t>(c - 'a' + 10);
                    else return 0;
                    v = (v << 4) | d;
                }
                return digits ? v : 0;
            }
            return ToStringId64(look);
        }

        // ---- our spawns get their own name; the real spawn keeps the spawner ----------------------
        // The engine names every c-lev-1 spawn "lev" (user id; not in the spawner record: the dump holds only
        // "c-lev-1" names and 12 schema properties, none "lev"), and with multi-spawn the spawner's handle
        // (+0x60 slot, +0x68 process id) moves to the new process. Name lookups and spawner lookups both found our copy,
        // so the real Lev stopped. After our spawn the spawner gets the real spawn back, and the copy takes a
        // unique user id (through the engine's rename, see SetNamesRaw).
        struct SpawnerHandle { uint8_t raw[16] = {}; };
        bool WriteBytes(uintptr_t at, const void* p, size_t n)
        {
            return Readable(at, n, true) && SafeRW(at, const_cast<void*>(p), n, true);
        }
        uintptr_t LiveProcOf(const uint8_t raw[16])
        {
            uintptr_t slot = 0, p = 0;
            uint32_t pid = 0, ppid = 0;
            std::memcpy(&slot, raw, 8);
            std::memcpy(&pid, raw + 8, 4);
            if (!slot || !pid || !SafeRead(slot + 8, &p, 8) || !p || !SafeRead(p + 0x94, &ppid, 4) || ppid != pid) return 0;
            return p;
        }
        // rename with the engine's own Process_SetNames exe+1342320 (what dc set-object-full-id calls): unregister if
        // registered (proc+8 bit 0x40), write +0xB0/+0xB8/+0xC0, rename notify (vtable+0x1A8), register again. Called on the
        // copy's pointer, not by name, so a real spawn that shares the name can never be the one renamed.
        bool SetNamesOk()
        {
            static int s_ok = -1;
            if (s_ok < 0) {
                static const uint8_t kSetNames[] = { 0x40, 0x53, 0x56, 0x57, 0x41, 0x56, 0x48, 0x83, 0xEC, 0x48, 0x48, 0x8B, 0x05 };
                s_ok = (ExeIs160() && SigAt(0x1342320, kSetNames, sizeof kSetNames)) ? 1 : 0;
            }
            return s_ok == 1;
        }
        __declspec(noinline) bool SetNamesRaw(uintptr_t proc, StringId64 bare, StringId64 ns, StringId64 full)
        {
            using Fn = void(__fastcall*)(uintptr_t, StringId64, StringId64, StringId64);
            __try { reinterpret_cast<Fn>(g_base + 0x1342320)(proc, bare, ns, full); return true; }
            __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
        }
        // ObjMgr_Register exe+144AC20 (objmgr = GetSubsystem exe+1270A80 id 0x13), what Process_SetNames calls
        bool ObjMgrRegisterOk()
        {
            static int s_ok = -1;
            if (s_ok < 0) {
                static const uint8_t kReg[] = { 0x48, 0x89, 0x5C, 0x24, 0x18, 0x55, 0x56, 0x57, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57 };
                static const uint8_t kSys[] = { 0x8B, 0xC1, 0x48, 0x8D, 0x0D, 0x27, 0x01, 0xFE, 0x02, 0x48, 0x8B, 0x04, 0xC1, 0xC3 };
                s_ok = (ExeIs160() && SigAt(0x144AC20, kReg, sizeof kReg) && SigAt(0x1270A80, kSys, sizeof kSys)) ? 1 : 0;
            }
            return s_ok == 1;
        }
        __declspec(noinline) bool ObjMgrRegisterRaw(uintptr_t proc)
        {
            using Sys = uintptr_t(__fastcall*)(uint32_t, uint32_t);
            using Fn = void(__fastcall*)(uintptr_t, uintptr_t);
            __try {
                const uintptr_t om = reinterpret_cast<Sys>(g_base + 0x1270A80)(0x13, 0);
                if (!om) return false;
                reinterpret_cast<Fn>(g_base + 0x144AC20)(om, proc);
                return true;
            }
            __except (EXCEPTION_EXECUTE_HANDLER) { return false; }
        }
        // our copy's spawn registered the real spawn's name over the real one (ObjMgr_MapInsert exe+144BC60 assigns
        // over an existing key) and the copy's rename then removed that entry (ObjMgr_Unregister exe+144A840 drops the node
        // whose handle is the copy), so the real Lev was gone by name: TickLocalBuddy announced "gone", the partner despawned
        // its Lev copy, and ss-buddy-manager lost 'lev. Register the real spawn again (insert-or-assign: idempotent).
        const char* RelinkRealName(uintptr_t real, StringId64 name)
        {
            StringId64 ids[3] = {};
            uint8_t flags = 0;
            uintptr_t slot = 0;
            if (static_cast<uintptr_t>(DcManager::LookupObject(name)) == real) return "still found by name";
            if (!SafeRead(real + 0xB0, ids, sizeof ids) || !ids[0] || ids[2] != name) return "not re-registered (other name)";
            if (!SafeRead(real + 8, &flags, 1) || !(flags & 0x40)) return "not re-registered (never registered)";
            if (!SafeRead(real + 0x80, &slot, 8) || !slot) return "not re-registered (no handle)";
            if (!ObjMgrRegisterOk()) return "not re-registered (register function not verified)";
            if (!ObjMgrRegisterRaw(real)) return "re-register FAULTED";
            return static_cast<uintptr_t>(DcManager::LookupObject(name)) == real ? "re-registered, found by name again" : "re-registered, lookup STILL fails";
        }
        // after our SPAWN_ENTITY: returns the copy's new name, or npc when nothing was renamed
        StringId64 OwnSpawnAfter(const SpawnerInfo& s, const SpawnerHandle& before, StringId64 npc)
        {
            uint8_t after[16];
            if (!npc || !SafeRead(s.sp + 0x60, after, sizeof after)) return npc;
            uint64_t bSlot, aSlot;
            uint32_t bPid, aPid;
            std::memcpy(&bSlot, before.raw, 8); std::memcpy(&bPid, before.raw + 8, 4);
            std::memcpy(&aSlot, after, 8);      std::memcpy(&aPid, after + 8, 4);
            const uintptr_t copy = LiveProcOf(after);
            if (!copy || !coop::SpawnHandleMoved(bSlot, bPid, aSlot, aPid)) return npc;     // the level's own spawn moved
            const uintptr_t real = LiveProcOf(before.raw);
            // s5: put the handle back even with no real spawn: a non-multi-spawn spawner with a live +0x60 spawn
            // refuses the game's own wait-spawn-entity (exe+D606D0 returns null), so 'lev never came if our copy was first
            const bool kept = WriteBytes(s.sp + 0x60, before.raw, sizeof before.raw);
            static uint32_t s_n = 0;
            char name[24];
            snprintf(name, sizeof name, "pnr-copy-%u", ++s_n);
            const StringId64 id = ToStringId64(name);
            StringId64 ids[3] = {};                       // +0xB0 bare, +0xB8 namespace, +0xC0 full
            StringId64 now = 0;
            const char* fail = nullptr;
            if (!SetNamesOk()) fail = "rename function not verified";
            else if (!SafeRead(copy + 0xB0, ids, sizeof ids) || ids[2] != npc) fail = "user id not at +0xC0";
            else if (!SetNamesRaw(copy, id, ids[1], id)) fail = "rename faulted";
            else if (!SafeRead(copy + 0xC0, &now, 8) || now != id) fail = "rename did not stick";
            const StringId64 got = fail ? npc : id;
            if (!fail && real) RelinkRealName(real, npc);
            if (fail || !kept) TO1_LOG("[partner] WARNING: the copy is not kept apart from the level's own character (%s)\n", fail ? fail : "spawner not restored");
            return got;
        }

        StringId64 SpawnPartnerNpcEx(const Vector3& pos, const Quaternion& rot, const char* look, bool allowNrLook)
        {
            // Multi-spawn: the engine's spawn routine (FUN_140d606d0, behind spawn-entity-at-with-look)
            // checks spawner byte +0x81 bit 0x10. Clear = if the spawner's NPC already exists it is
            // REUSED and moved (that is how the partner used to take over a story NPC); set = a new
            // entity is always created. Only that one bit is set for the call and the byte is put
            // back. Spawners with +0x80 bit 0x08 are refused by the engine and skipped here.
            constexpr uintptr_t kSpFlags0 = 0x80, kSpFlags1 = 0x81;
            constexpr uint8_t   kDisabled = 0x08, kMultiSpawn = 0x10;

            std::vector<SpawnerInfo> cands;
            PuppetSpawnerCandidates(cands);
            if (cands.empty()) {
                TO1_LOG("[partner] no copy: the loaded levels have no character to make it from\n");
                return 0;
            }
            const bool noReturn = coop::InNoReturn();
            const StringId64 lookSid = ParseLookSidImpl(look);
            if (noReturn && allowNrLook) coop::nrlook::GivePlayerAttachPoints(lookSid);
            int tried = 0;
            for (const SpawnerInfo& s : cands) {
                uint8_t f0 = 0, f1 = 0;
                if (!SafeRead(s.sp + kSpFlags0, &f0, 1) || !SafeRead(s.sp + kSpFlags1, &f1, 1)) continue;
                if (f0 & kDisabled) continue;
                if (tried >= 8) break;
                ++tried;

                const bool setBit = !(f1 & kMultiSpawn);
                if (setBit && !SafeWrite8(s.sp + kSpFlags1, static_cast<uint8_t>(f1 | kMultiSpawn))) continue;
                // c-lev-1 in No Return: look 0 unless explicitly verified all actors of lookSid
                // are resident (an unloaded look crashed at exe+14F8607).
                const bool hideoutLevLook0 = noReturn && s.name == "c-lev-1" && !allowNrLook;
                const StringId64 useLook = hideoutLevLook0 ? 0 : lookSid;
                SpawnerHandle before;
                SafeRead(s.sp + 0x60, before.raw, sizeof before.raw);
                StringId64 npc = useLook ? ENTITY::SPAWN_ENTITY(s.sid, pos, rot, useLook) : 0;
                if (!npc) { SafeWrite8(s.sp + kSpFlags0, f0); npc = ENTITY::SPAWN_ENTITY(s.sid, pos, rot, 0); }
                if (setBit) SafeWrite8(s.sp + kSpFlags1, f1);
                npc = OwnSpawnAfter(s, before, npc);
                // s5: our spawn's +0x80 bits (1/2 spawned, 4 killed, 8 = last spawn FAILED) are not the level's:
                // bit 8 makes exe+D606D0 refuse every later spawn on this spawner, the game's own Lev included
                SafeWrite8(s.sp + kSpFlags0, f0);

                const bool reused = npc != 0 && npc == s.sid;      // the level's own NPC came back, not a copy
                if (!npc || reused) TO1_LOG("[partner] the copy could not be made from \"%s\"%s\n", s.name.c_str(), reused ? ": the level's own character came back" : "");
                if (npc) return npc;
            }
            TO1_LOG("[partner] WARNING: no copy after %d tries (at %.1f %.1f %.1f)\n", tried, pos.x, pos.y, pos.z);
            return 0;
        }
    }

    StringId64 SpawnPartnerNpc(const Vector3& pos, const Quaternion& rot, const char* look)
    {
        // WI2: in No Return the partner wears their real look once all its actors are resident
        // (SafeRW Look2 walk + IsActorLoaded); while they stream the spawn waits, then c-lev-1 look 0.
        g_partnerLookWait = false;
        bool allowNrLook = false;
        if (InNoReturn()) {
            const auto act = coop::nrlook::PreparePartnerLook(ParseLookSidImpl(look), GetTickCount64());
            if (act == coop::nrlook::PartnerLookAction::Wait) { g_partnerLookWait = true; return 0; }
            allowNrLook = act == coop::nrlook::PartnerLookAction::UseRealLook;
        }
        return SpawnPartnerNpcEx(pos, rot, look, allowNrLook);
    }

    StringId64 SpawnExtraBuddyCopy(const Vector3& pos, const Quaternion& rot, uint64_t lookSid)
    {
        if (!InNoReturn()) return 0;
        constexpr uintptr_t kSpFlags0 = 0x80, kSpFlags1 = 0x81;
        constexpr uint8_t   kDisabled = 0x08, kMultiSpawn = 0x10;
        std::vector<SpawnerInfo> cands;
        PuppetSpawnerCandidates(cands);
        for (const SpawnerInfo& s : cands) {
            uint8_t f0 = 0, f1 = 0;
            if (!SafeRead(s.sp + kSpFlags0, &f0, 1) || !SafeRead(s.sp + kSpFlags1, &f1, 1)) continue;
            if (f0 & kDisabled) continue;
            const bool setBit = !(f1 & kMultiSpawn);
            if (setBit && !SafeWrite8(s.sp + kSpFlags1, static_cast<uint8_t>(f1 | kMultiSpawn))) continue;
            SpawnerHandle before;
            SafeRead(s.sp + 0x60, before.raw, sizeof before.raw);
            StringId64 npc = lookSid ? ENTITY::SPAWN_ENTITY(s.sid, pos, rot, lookSid) : 0;
            if (!npc) { SafeWrite8(s.sp + kSpFlags0, f0); npc = ENTITY::SPAWN_ENTITY(s.sid, pos, rot, 0); }
            if (setBit) SafeWrite8(s.sp + kSpFlags1, f1);
            npc = OwnSpawnAfter(s, before, npc);
            SafeWrite8(s.sp + kSpFlags0, f0);                    // s5: see SpawnPartnerNpcEx
            if (!npc) continue;
            // Reject if the engine returned the level's own base c-lev-1 or an existing partner puppet
            bool collision = (npc == s.sid);
            for (NetPlayer& p : NetPlayers::Remotes())
                if (p.npcSid == npc) collision = true;
            if (!collision) return npc;
        }
        return 0;
    }

    namespace {
        // the process's spawner: proc vtable +0x180, the call exe+D4EFC0 (kill-entity) makes
        __declspec(noinline) uintptr_t SpawnerOfRaw(uintptr_t proc)
        {
            using Fn = uintptr_t(__fastcall*)(uintptr_t);
            const uintptr_t vt = Rd<uintptr_t>(proc);              // loads through Rd, clang's __try covers calls only
            const uintptr_t fn = vt ? Rd<uintptr_t>(vt + 0x180) : 0;
            if (!fn) return 0;
            __try {
                return reinterpret_cast<Fn>(fn)(proc);
            }
            __except (EXCEPTION_EXECUTE_HANDLER) { return 0; }
        }
    }

    uint8_t* KillRedirectBegin(uint64_t proc)
    {
        if (!proc || !ExeIs160() || !Readable(proc, 8)) return nullptr;
        const uintptr_t sp = SpawnerOfRaw(proc);
        uint8_t raw[16], f81 = 0;
        if (!sp || !SafeRead(sp + 0x60, raw, sizeof raw) || !SafeRead(sp + 0x81, &f81, 1)) return nullptr;
        const uintptr_t live = LiveProcOf(raw);
        if (!coop::KillNeedsRedirect(f81, live, proc)) return nullptr;
        f81 |= 0x10;
        if (!WriteBytes(sp + 0x81, &f81, 1)) return nullptr;
        return reinterpret_cast<uint8_t*>(sp + 0x81);
    }

    void KillRedirectEnd(uint8_t* flag81)
    {
        uint8_t f = 0;
        if (!flag81 || !SafeRead(reinterpret_cast<uintptr_t>(flag81), &f, 1)) return;
        f &= ~0x10;
        WriteBytes(reinterpret_cast<uintptr_t>(flag81), &f, 1);
    }
}
