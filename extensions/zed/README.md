# Lean4Game for Zed (local preview)

Open a generated **proof folder**, not this repository. Only `.leangame` files
use the LeanGame language. The extension supplies lexical highlighting and
starts the [companion](../../companion/README.md) over stdio. Lean runs on the
game server. **Unsaved edits to registered proof files are sent there.**

## Build and install on macOS

First follow the [companion setup](../../companion/README.md#try-it-with-docker)
to run `play open`. Keep the same checkout and Compose project for all clients.
Quit Zed before installing. From the repository root:

```sh
docker compose build companion
package=$(mktemp -d)
docker build --output "type=local,dest=$package" extensions/zed
```

The Docker build produces a ready-to-load extension, including both WASM
modules. It tests the compiled grammar with the packaged highlight query.
Use the local package rather than Zed’s “Install Dev Extension”, which builds
on the host and expects a separate published parser repository.

```sh
installed="$HOME/Library/Application Support/Zed/extensions/installed/lean4game"
mkdir -p "$(dirname "$installed")"
mkdir "$installed" && cp -R "$package/." "$installed/"
export PATH="$PWD/extensions/zed/bin:$PATH"
zed "$HOME/Lean4GameProofs/testgame"
```

For subsequent launches add the **absolute** `extensions/zed/bin` path to
your shell profile. The executable must stay in the checkout so it can find
`compose.yaml`; it does not use a Compose file from the proof directory.
`docker` and `lean4game-lsp` must both be visible to Zed. To update, quit Zed
and move the old `lean4game` package out of `installed` before copying the new
one. To uninstall, move just that package out and restart Zed. This does not
remove any proofs or progress.

## Play and check the installation

1. Start the game server used by `play open`. Open the starting file printed by `play open`
   (`HelloWorld/01.leangame` in older TestGame workspaces). Check that the status bar says **LeanGame**. A normal `.lean`
   file beside it should keep its own language and server.
2. In Zed settings set **Terminal → Dock** to **Right** (`"terminal": {"dock":
   "right"}`). Open the terminal there. Run `lean4game` from the proof folder
   or a world subfolder. The terminal shows
   goals, chat and inventory; the editor shows the proof.
3. Type `rw [g]`. Request completion and hover over `rw`. Try an invalid
   tactic to check diagnostics, then replace it with `rw [h]` on the next line.
   Confirm the terminal previews the proof and a save records completion.
4. Press `n` in the dock. Check that the second proof opens in Zed and the
   dock returns to Chat. Use **Map** to revisit level 1 and verify the saved
   proof remains. If automatic opening is unavailable, use the path in Chat.
   You can hide the project panel with Zed’s **Toggle Project Panel** action.
5. Switching tabs alone is not an LSP edit. For explicit focus, use the **Map** tab
   in the dock, or run a Zed task with the command below. `$ZED_FILE` and
   `$ZED_WORKTREE_ROOT` are Zed **task** variables, not ordinary shell variables.

```sh
cd "$ZED_WORKTREE_ROOT" && lean4game focus "${ZED_FILE#"$ZED_WORKTREE_ROOT"/}"
```

The first client hosts the coordinator until the last client leaves. Close
both before rebuilding the companion. Highlighting knows common tactics, not
the current inventory. Completion includes permitted tactics even when the game hides them in the
inventory. Hidden theorems and definitions stay hidden. Suggestions use the
last matching proof steps, not full Lean elaboration at the cursor. Browser saves are separate.

## Vim shortcuts without leaving the proof

Start `lean4game` in the game terminal once. The LeanGame extension supplies
`Lean4Game: …` tasks in **task: spawn**. Copy the object from
[vim-keymap.json](vim-keymap.json) into the array in `~/.config/zed/keymap.json`.
The shortcuts only apply in normal mode in `.leangame` editors. For example:

```json
{
  "context": "Editor && vim_mode == normal && extension == leangame",
  "bindings": {
    "space g n": ["task::Spawn", {"task_name": "Lean4Game: next"}],
    "space g 2": ["task::Spawn", {"task_name": "Lean4Game: inventory"}]
  }
}
```

After `Space g`, press `1` / `2` / `3` for Chat / Inventory / Map, `t` to
cycle, `n` / `p` for next / previous, `i` for a hint, `r` to retry, or `0`
for help. Use `h j k l` after the same prefix to move, `Enter` to select,
and `b` to go back. These tasks neither save edits nor focus the terminal.
They target the dock's current level in the workspace containing the file.
Save a completed proof before moving on. Switching between already-open Zed
buffers alone does not change the dock's level.

Alternatively, run **lsp command selector: toggle** and pick `lean4game.next`,
`lean4game.inventory`, etc. These commands use the running language server.
From another shell in the game folder, use `lean4game send next` or
`lean4game send inventory`. Restart both the language server and the dock
after upgrading the companion so they use the same protocol.

## Lean symbol input

In a registered `.leangame` proof, type `\` followed by a Lean abbreviation
in insert mode and accept the completion with Tab. For example, `\N` → ℕ,
`\forall` → ∀, `\dvd` → ∣, `\le` → ≤, `\to` → →, and `\alpha` → α.
With snippet support, `\<>` places the cursor inside ⟨⟩. Use **editor: show
completions** if automatic suggestions are off. This is completion-based,
not automatic replacement on Space. It uses the browser's Lean abbreviation
library locally and doesn't wait for the proof checker.
