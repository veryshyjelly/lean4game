## 1. Workspace and terminal milestone
- [x] 1.1 After shared gameplay parity, add the companion workspace and separate Docker targets. Implement `open`, trusted manifests and non-destructive regeneration.
- [x] 1.2 Implement coordinator, atomic progress storage, session cleanup, save watching and `focus`. Test unrelated files, path escapes, renamed files and two-level isolation.
- [x] 1.3 Implement `tui` with goals, authored chat, hidden hints, inventory search, levels and offline/retry states.
- [x] 1.4 Verify a complete TestGame level and progress reload in Docker without the LSP or browser.

## 2. Lightweight language server
- [x] 2.1 Implement stdio lifecycle, private coordinator connection, per-document revisions and live-buffer precedence. Test deduplication and stale responses.
- [x] 2.2 Add filtered inventory completions, template snippets, documentation and hypothesis hover, and diagnostic position mapping. Test difficulty modes and Unicode.
- [x] 2.3 Run Docker protocol fixtures with and without the TUI; verify last-client shutdown and expired-session recovery.

## 3. Zed integration
- [x] 3.1 Add thin Zed extension with a tested tactic grammar and adapter launch. Document right docking and explicit focus via `$ZED_FILE`.
- [x] 3.2 Verify extension build, standalone tactic fixtures and `.lean` isolation in Docker. Document manual Zed acceptance steps and remaining limitations.

## Verification notes

- `open` and the interim one-shot `check` command are available in the [companion guide](../../../companion/README.md). The CLI uses the shared gameplay client and has no Lean or browser dependency.
- Docker `companion-checks`: type check and eight offline tests passed, including two-level isolation, modified manifests, link rejection, edits during a check, timeout cleanup and invalid saves.
- A separate Compose project opened the live TestGame preview and solved `HelloWorld/1` from an external proof directory. A separate Docker smoke confirmed the initial goal, public hint, completed save, unlocks and unchanged proof after reopening. This checked the one-shot path.
- Terminal milestone: `docker compose run --rm --build companion-checks` passed type checking and 12 offline tests, including focus across the private socket, retry, hidden hints and cancellation on level switches.
- Against the live Docker TestGame preview, an external proof folder was edited from the host. The terminal displayed the initial goal, filtered inventory, revealed only the first hidden hint on request, checked an atomic save, recorded the completion and rewards, followed a second-container focus command and reloaded progress after restart. Native change events were missed on the host bind mount; polling registered paths passed the same exercise.
- Language server: `docker compose run --rm --build companion-checks` passed type checking and 18 offline tests. Stdio fixtures used a mock game API with and without a terminal, including a 404 restart, Unicode warnings, hover and completion. Coordinator tests covered editor-first startup, stale revisions, disk conflicts, save reuse and final disconnect. Zed and live editor acceptance remain separate.
- Zed preview: Docker built the locked Rust adapter and a separate `leangame` WASM parser, loaded the grammar and highlight queries for standalone and partial proofs, and checked suffix isolation and launcher arguments. The [installation and acceptance guide](../../../extensions/zed/README.md) covers right docking and focus. Actual Zed UI acceptance remains manual.
