// Modified for Psychies No Return Co-op by Psych since 2 December 2026. GPL-3.0; terms: NOTICE and, for Psych's changes, NOTICE-PSYCHIES.
#pragma once

namespace coop::version {
    // Shown on the status line and compared between the two PCs when one joins the other's Steam lobby. Bump it for every
    // build you hand out, with src/loader/version.rc and CHANGELOG.md (package.ps1 refuses to pack when they disagree).
    inline constexpr const char* kPsyName = "PNR 1.0";
    // Compared when a friend enters the lobby, and in the first line of the log. Raise the number when a DLL is handed out
    // under a name that was used before: an old and a new one played together and nothing said so.
    inline constexpr const char* kPsyBuild = "PNR 1.0 build 15";
}
