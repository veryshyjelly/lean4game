## Context

Use ordinary files, Zed's project tree and a right-docked terminal. Standard LSP does not reliably report active tab changes. Proof results are step based, not arbitrary cursor-position Lean elaboration.

## Goals / Non-Goals

One companion for terminal and editor use, one coordinator per workspace. No custom Zed sidebars, browser requirement, accounts, unrestricted server RPC or general Lean IDE.

## Decisions

- `open` selects a trusted server and game. Store game identity and a relative-path to world/level manifest under `.lean4game/`. Generate proof-only `.leangame` files without overwriting existing solutions. Validate paths, handle collisions and reject traversal or symlink escapes. Require confirmation before sending text to a new server selected by workspace metadata.
- `tui` watches registered files on save. Show current file and level above goals, authored chat with explicit hint reveal, searchable inventory and level progress. Follow the last edit/save; `focus <path>` explicitly switches context without modifying text. Persist portable progress atomically, separately from proof files.
- Keep one local coordinator behind a private workspace socket. Either client can start it. It owns session lifecycle, focus, per-file revisions and proof scheduling. Prefer live LSP buffers over disk notifications, deduplicate saves and ignore late results. Disconnecting one client must not stop another.
- `lsp` uses stdio for document events, completion, hover and diagnostics. Use shared source mapping. Offer available inventory and local hypotheses from the last applicable step. Lean determines restriction severity. Static highlighting belongs to a tested tactic-compatible grammar in `extensions/zed`, not the LSP.

## Risks / Trade-offs

Completion is advisory, not type-directed. Keep proof text local on disconnect, show stale status and allow retry. Do not send unrelated files. Build and test through Docker; keep companion dependencies out of the deployed web runtime. Package distribution separately from initial integration.
