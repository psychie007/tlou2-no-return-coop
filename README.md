# Psychies No Return Co-op

Based on Twelve Weeks by Kellie - https://github.com/kelliex3/Twelve-Weeks

Online two-player co-op for the **No Return** mode of **The Last of Us Part II Remastered** (PC, Steam, game
1.6.0). Two Steam friends play the same No Return run together, started from a MULTIPLAYER row in the main menu.

This is a **modified version** of [TLOU2 Campaign Co-op](https://github.com/cheese123113/TLOU2-Coop) by
cheese123113, changed by Psych since 2 December 2026 (see [CHANGELOG.md](CHANGELOG.md)). TLOU2 Campaign Co-op is
built on the client source of [Twelve Weeks](https://github.com/kelliex3/Twelve-Weeks) by Kellie and
contributors. This mod is not Twelve Weeks or TLOU2 Campaign Co-op, and it is not made or endorsed by their authors.

Unofficial fan project, not affiliated with or endorsed by Naughty Dog or Sony Interactive Entertainment. "The Last
of Us" is a trademark of its owner. You need your own copy of the game on Steam. No game files are included.

Most of the code was written with AI coding tools

## What you get

- Assault, Hunted, Holdout, Capture and the boss encounters, for two players.
- The same run on both PCs: you pick the encounter cards together, and waves, timers and supply drops match.
- Shared enemies: they see, hear and attack both of you, and hits, kills and executions show on both screens.
- Downed and revive: a killing hit puts you on the ground, and your partner can help you up.
- An enemy has grabbed your partner? Pull it off them from behind or from the side.
- A lobby in the main menu with Steam invites. No port forwarding.
- Options: Shared Hideout, Shared Loot, Co-op Difficulty (Normal, Harder, Hardest) and Downed (off, 20 to 60 seconds).

## Install

Download the player zip ([`Psychies-No-Return-Coop-1.0.zip`](https://github.com/psychie007/tlou2-no-return-coop/releases/latest)),
not the source. Both players need the same version.

1. Close the game. Open the game folder: Steam > Library > right-click The Last of Us Part II > Manage > Browse
   local files.
2. If a `winmm.dll` is already there, it belongs to another mod (for example TLOU2 Campaign Co-op, Twelve Weeks or
   ndmodloader). Only one mod can use that file: rename it to `winmm.dll.bak`. TLOU2 Campaign Co-op also has a
   `tlou2-coop.ini`: rename that one to `tlou2-coop.ini.bak`.
3. Copy everything from the zip into that folder and start the game from Steam.

To uninstall, delete `winmm.dll`, `tlou2-coop.ini`, `tlou2-coop.log`, `tlou2-coop.prev.log` and the folder
`Psychies-No-Return-Coop` (rename `winmm.dll.bak` and `tlou2-coop.ini.bak` back if you had them).

How to play, the options, the settings file and the known limits are in [INSTALL.txt](dist/INSTALL.txt), the same
text that is in the zip.

## Bugs

Open an [issue](https://github.com/psychie007/tlou2-no-return-coop/issues) with `tlou2-coop.log` of **both**
players. The file is next to `tlou-ii.exe`; the one of the session before is `tlou2-coop.prev.log`.

## Privacy

The mod has no server, account, telemetry or updater. During a session it talks only to your partner's game, through
Steam's own peer-to-peer networking. Opening the MULTIPLAYER page creates a friends-only Steam lobby. Steam holds it with the mod's
name, its version and whether a session is running, and your Steam friends can see and join it. As in any peer-to-peer
game your partner sees your Steam profile, and when Steam picks a direct connection instead of a Valve relay, your IP
address is visible to their PC ("Never" under Steam > Settings > In-Game > Steam Networking prevents that).

The log stays on your own disk until you send it to somebody. It holds no player or computer names, no Steam ids, no IP
addresses and no folder paths, so you can post it in public. Its times are in UTC.

## Building

You need Windows 10 / 11, Visual Studio 2022 or newer (or its Build Tools) with "Desktop development with C++",
[LLVM](https://github.com/llvm/llvm-project/releases) (`clang-cl`, `lld-link`, `llvm-ml`, `llvm-rc`, `llvm-strip`),
[CMake](https://cmake.org) 3.25+, [Ninja](https://ninja-build.org) and Git on the PATH. In an "x64 Native Tools Command
Prompt for VS" (the first configure downloads safetyhook and Zydis from GitHub at fixed versions):

```bat
copy local-config.cmake.example local-config.cmake
rem now edit local-config.cmake: name one existing folder, the built DLL is copied there
rem (not the game folder: a winmm.dll in it would be overwritten)
cmake --preset ninja-release
cmake --build --preset ninja-release
```

The result is `build-ninja-release\bin\winmm.dll`. `powershell -ExecutionPolicy Bypass -File install.ps1
-GameDir "<game folder>"` puts it into the game and keeps an existing `winmm.dll`; `uninstall.ps1`, started the same way,
puts that one back. No game data is needed to build.

`psychies\tests\run-tests.bat` builds and runs the offline tests (after the build above; no game, no Steam).
`powershell -ExecutionPolicy Bypass -File package.ps1` makes the two release zips (the player zip and the source zip) in
`dist\`.

## Where things are

- `src/coop/`: the co-op layer. Lobby and MULTIPLAYER page (`mpmenu`, `lobby`, `lobbylink`), session and partner
  (`coop`), enemies (`enemysync`), downed and revive (`downed`), world and loot (`worldsync`, `lootsync`), sound
  (`audiosync`).
- `src/net/`: networking over Steam, the partner's character and animation replication (from Twelve Weeks).
- `src/engine/`, `src/loader/`: game access and the `winmm.dll` proxy.
- `psychies/tests/`: offline tests.

## Credits

Created by Psych. The full list with licences is in [CREDITS.md](psychies/CREDITS.md); the game shows a short form
under MULTIPLAYER > CO-OP OPTIONS > MORE > CREDITS.

- [TLOU2 Campaign Co-op](https://github.com/cheese123113/TLOU2-Coop) by cheese123113 (GPL-3.0): the project this is a
  modified version of.
- [Twelve Weeks](https://github.com/kelliex3/Twelve-Weeks) by Kellie and contributors (GPL-3.0 with the attribution
  term in [NOTICE](NOTICE)): networking, partner characters, animation replication, downed and revive.
- [NdGameSdk](https://github.com/VIPO777/NdGameSdk) by VIPO777 (ChartedClickers) and
  [t2-pak-research](https://github.com/icemesh/t2-pak-research) by icemesh (MIT): game structures and memory helpers.
- [safetyhook](https://github.com/cursey/safetyhook) by cursey (Boost Software License 1.0),
  [Zydis](https://github.com/zyantific/zydis) and [Zycore](https://github.com/zyantific/zycore-c) by zyantific (MIT).

## License

Copyright (C) 2026 Psych, cheese123113, Kellie and the Twelve Weeks contributors.

This program is free software: you can redistribute it and/or modify it under the terms of the GNU General Public
License version 3 ([LICENSE](LICENSE)). It comes with ABSOLUTELY NO WARRANTY. Additional attribution terms under
section 7 of that licence apply: [NOTICE](NOTICE) for the parts from Twelve Weeks and
[NOTICE-PSYCHIES](NOTICE-PSYCHIES) for the parts written by Psych. Licences of the other code: [licenses/](licenses).

**Attribution is mandatory.** If you use this mod or any part of it in your own work, keep both notice files, mark your
work as modified, and show these two lines in your README (or main description page), on your release / download page and
in your credits screen:

    Based on Psychies No Return Co-op by Psych - https://github.com/psychie007/tlou2-no-return-coop
    Based on Twelve Weeks by Kellie - https://github.com/kelliex3/Twelve-Weeks
