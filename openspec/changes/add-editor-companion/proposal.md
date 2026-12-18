## Why

Let players use their editor without installing local Lean or maintaining a second graphical game UI. Depends on `share-gameplay-core`.

## What Changes

- Add an in-repository companion workspace with `open`, `tui`, `focus` and `lsp` commands. Start with terminal-only play on save.
- Map local proof files to levels and show goals, authored chat, hints, inventory and progress in a terminal.
- Add game-aware completion, hover and diagnostics over stdio, plus a thin Zed language extension for syntax highlighting and adapter launch.

## Capabilities

### New Capabilities
- `terminal-play`: file-backed level workspaces and terminal gameplay.
- `game-language-support`: game-aware document services and Zed integration.

### Modified Capabilities
None.

## Impact

New companion and extension directories, Docker checks, workspace metadata and docs. No new public server endpoints, full remote LSP, AI chat or local Lean requirement.
