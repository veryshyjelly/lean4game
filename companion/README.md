# Lean4Game companion

The companion opens a prebuilt game as ordinary proof files. `check` submits one
saved proof to the selected server. It does not need a local Lean installation,
a browser session or a particular editor. `tui` follows saves in a persistent
terminal. `lsp` provides game-aware language support over stdio. For highlighting
and automatic startup, see the [Zed preview](../extensions/zed/README.md).

## Browse and open games from anywhere

Build `docker compose build companion` once from the repository root and put
its `extensions/zed/bin` directory on your PATH. The launcher uses Docker for
catalog and game requests. No local Lean installation is needed.

```sh
lean4game ls                       # all published games, IDs and level counts
lean4game open nng4                # create or resume; open the proof in Zed
lean4game open leanprover-community/nng4 --no-editor
lean4game config                   # show current settings
lean4game config --workspace "$HOME/Math Proofs"
lean4game config --server https://lean4game.veryshyjelly.in
```

The defaults are `~/Lean4GameProofs` and `https://lean4game.veryshyjelly.in`. Game
folders use the repository name. A short name must be unique; use the full ID
for ambiguous or unlisted games. Existing folders cannot switch owners or
servers. Choose a different workspace base for a name collision. Changing the
base does not move existing proofs. `config` (also `configure`) stores settings
under `$XDG_CONFIG_HOME/lean4game` or `~/.config/lean4game`. Pass `--server`
to `open` or `ls` for a one-command override. Use a Docker-reachable address,
e.g. `http://host.docker.internal:8000` for a server on your Mac.

Run `lean4game` in the opened project's terminal to play. If the `zed` command
is unavailable, open the printed folder and proof in your preferred editor.
Only open games on servers you trust: live proof checks send unsaved edits.

## Try it with Docker

From the repository root, use a **dedicated directory outside this checkout**.
The following example assumes the TestGame preview is already listening on the
Mac's port 8000. TestGame is a fixture, not part of every game catalog.

```sh
docker compose build companion
mkdir -p "$HOME/Lean4GameProofs/testgame"
LEAN4GAME_COMPOSE="$PWD/compose.yaml"
play() {
  docker compose -f "$LEAN4GAME_COMPOSE" run --rm \
    -v "$HOME/Lean4GameProofs/testgame:/app/proofs" companion "$@"
}
play open test/testgame --server http://host.docker.internal:8000
play tui
```

The terminal shows the hypotheses, goal and public hint. Open
the starting file printed by `play open` under `~/Lean4GameProofs/testgame` in your editor, enter just
these tactics below the commented question and save:

```lean
rw [g]
rw [h]
```

For files created before question headers were introduced, wait for the first
check, then open **Code Actions** in Zed (`Cmd+.` on macOS) and choose
**Insert level question**. This inserts comments at the top as an undoable
edit. Existing proofs are never rewritten by `open`. Leading `--` comments
and blank lines are ignored by proof checking; leave the tactics uncommented.

The terminal should show `Completed` and the level conclusion.
The player polls registered paths about twice a second so saves also work on
Docker bind mounts that don't forward filesystem events. It follows the last
saved proof, **not** every tab switch. Keep one terminal active per workspace.

With `extensions/zed/bin` on `PATH`, run **`lean4game`** from anywhere
inside the generated workspace instead of the full Compose command. The
launcher also accepts `lean4game focus HelloWorld/01.leangame` and
`lean4game check HelloWorld/01.leangame` for older numeric workspaces. Use the actual workspace-relative filenames for new games.

### Interactive dock

Click **Chat**, **Inventory**, or **Map**, or press `1`, `2`, or `3`.
The current proof stays above the tabs’ content. Scroll with the wheel or
arrow keys; click a row or press Enter to open it. Esc goes back one step.

- **Map** draws world dependencies from top to bottom. Click a name or its
  progress count, or move with the arrow keys and press Enter. For dense
  graphs or narrow panes, **Focus** shows the selected world's prerequisites
  and successors, with other worlds below. Choose a world to see only its levels. Single-world games skip
  the world picker. Strict mode dims locked entries. `✓` marks completions.
- **Inventory**: click **Search** or press `/` to filter. Enter accepts the
  filter; Esc cancels it. Open an item for the game's documentation.
- **Chat**: `h` reveals a hint. Save a completed proof, then click **Next**
  or press `n`. At forks choose a world. `p` goes back within a world,
  `r` retries, `?` shows help, and `q` quits.

Selecting a level creates its proof if needed. With an attached editor that
supports LSP `window/showDocument`, navigation requests that tab. Otherwise
open the path shown in Chat. Restarting `lean4game` follows the live editor
session if present, otherwise restores the last eligible terminal proof and
rechecks it. The last path lives in the private companion trust volume.

Mouse controls require a terminal that forwards SGR mouse reports.

### Line commands (piped input or `TERM=dumb`)

| Command | Effect |
| --- | --- |
| `levels` | Show numbered files, current focus and completed levels. |
| `focus 2` or `focus HelloWorld/02.leangame` | Change focus without editing. |
| `inventory` or `inventory rw` | List or search available tactics, definitions and theorems. |
| `help` or `?` | List commands. Press Enter to return to the proof. |
| `intro` | Read the full introduction. |
| `next` or `prev` | Follow unlocked successors or go back within a world. At forks use `focus` to choose. |
| `hint` | Reveal one more authored hint for this step, if available. |
| `retry` | Recheck after a server or connection failure. |
| `quit` | Stop watching; the last client closes the Lean session. |

From a second shell with the same `play` function, `play focus HelloWorld/02.leangame`
asks the running terminal to switch through a private Unix socket. The path is
relative to the **proof workspace** inside Docker, not the repository. For a
terminal opened in Zed, set `LEAN4GAME_COMPOSE` to the absolute checkout path
of `compose.yaml` when defining the function. No Zed extension is required.

For a single check instead of a persistent terminal, use
`play check HelloWorld/01.leangame`. Exit codes: 0 for success, 1 for an
incomplete or warning-only proof and 2 for command, workspace or transport
errors. Each one-shot invocation opens and closes its own Lean session.

## Language server

After building the companion and running `open`, an LSP client can launch this
command with the same Compose project and proof directory. Use `-T` to keep
stdin and stdout separate. The final argument is the absolute workspace root
as seen by the editor, not its location inside Docker.

```sh
proofs="$HOME/Lean4GameProofs/testgame"
docker compose -f "$LEAN4GAME_COMPOSE" run --rm -T \
  -v "$proofs:/app/proofs" companion lsp "$proofs"
```

This speaks LSP, not an interactive shell. Configure the client for
`.leangame` only, with full document sync. Only registered paths are submitted.
**Unsaved text is sent to the selected server** for live checks. Save the
matching proof to record progress and unlock items. The terminal follows the
latest proof edit; use `focus` when switching tabs without editing.

Completion uses the available inventory and hypotheses from matching preceding
steps, not type-directed Lean elaboration. Clients supporting snippets get
placeholders from tactic templates. Hover shows local types or game docs.
Lean supplies the severity and message of each diagnostic.

One editor and one terminal can share a workspace. The first process hosts
the coordinator, so it can remain running after its client quits until the
other client disconnects. Do not force-stop the host while playing.

## Files and trust

- Choose the server explicitly. For another deployment, substitute its HTTPS
  server root and `owner/repository`, and use a different proof directory.
  `open` fetches the game graph and creates only the starting proof. `check`, `tui` and `lsp` send the selected proof, its level,
  inventory and difficulty, not the rest of the folder.
- `open` records the game and level mapping in `.lean4game/manifest.json`.
  Repeating it refreshes the mapping without renaming existing paths or replacing solutions. Close both clients before refreshing. Unrelated files
  are not adopted. Restore a renamed proof to its original path to check it.
- The Compose `companion-trust` volume holds a separate trusted copy. A changed
  manifest, moved workspace or lost trust record may require opening a fresh
  directory and copying your own proofs and progress into it. Do not copy a
  manifest from another workspace. Keep using the same Compose project.
- `.lean4game/progress.json` uses the shared single-game export format. It is
  local to the workspace and does not automatically sync with the browser.
  A check never rewrites the proof file. Avoid running simultaneous checks in
  the same workspace; a busy save lock fails rather than overwriting progress.

Run the isolated TypeScript and file tests with
`docker compose run --rm --build companion-checks`.


For the opt-in Natural Number Game smoke test, use a server hosting
`leanprover-community/nng4`. This submits only the fixture `rfl` proof from a
disposable Docker workspace. The later fork uses simulated progress.

```sh
docker compose build companion-checks
docker run --rm lean4game-companion-checks node companion/tests/nng-smoke.mjs https://lean4game.veryshyjelly.in
```
