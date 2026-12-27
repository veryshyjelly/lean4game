# Lean4Game for Zed

Open your **proof library** with `lean4game open`, not this repository. Only `.leangame` files
use the LeanGame language. The extension supplies lexical highlighting and
starts the [companion](../cli/README.md) over stdio. Lean runs on the
game server. **Unsaved edits to registered proof files are sent there.**

The [one-line Docker installer](../README.md#play-locally) includes this extension.
If you used it, restart Zed and skip to [playing](#play-and-check-the-installation).

## Install from source

Quit Zed. After [cloning Lean4Game](../README.md#standalone-client-from-source),
run `./install.sh --zed` from the repository root. Docker builds the CLI and
extension without a local Rust or Lean toolchain. Restart Zed with `lean4game`
on PATH.

To replace an existing extension, quit Zed and move the old `lean4game` folder
outside `installed/` first. Its location is:

- macOS: `~/Library/Application Support/Zed/extensions/installed/lean4game`
- Linux: `${XDG_DATA_HOME:-$HOME/.local/share}/zed/extensions/installed/lean4game`

## Install from the image

Start the [local server manually](../README.md#manual-installation). Quit Zed and run the
following **once** on the host (skip this if you already used `--zed`):

```sh
kit=$(mktemp -d)
docker cp lean4game:/opt/lean4game/. "$kit/"
sh "$kit/install.sh" --zed
export PATH="$HOME/.local/bin:$PATH"
lean4game open
```

The installer includes the CLI, WASM language adapter, grammar and queries.
Use the regular desktop build of Zed. This is a local extension, not a
marketplace install. See [upgrade paths](../README.md#resume-and-upgrade).

## Play and check the installation

1. Choose Natural Number Game (`nng4`) on the game map. The launcher opens the
   whole library and the starting proof. Check that the status bar
   says **LeanGame**. A normal `.lean` file should keep its own language server.
2. In Zed settings set **Terminal → Dock** to **Right** (`"terminal": {"dock":
   "right"}`). Open the terminal there. Run `lean4game` at the library root.
   The **Goals** tab shows the level guide below the proof state.
3. In NNG Tutorial level 1 try an invalid tactic to see diagnostics. Replace
   it with `rfl` below the question. Check the preview, then save to complete.
4. Press `n` in the dock. Check that the second proof opens in Zed and the
   dock returns to Goals. Use **Map** to revisit level 1 and verify the saved
   proof remains. If automatic opening is unavailable, open the level file manually.
   You can hide the project panel with Zed’s **Toggle Project Panel** action.
5. Press `g` in the dock or click **‹ Games** on the Map tab to change games.
   Keep the library (`~/Lean4GameProofs` by default) open as one worktree so
   Zed can show sibling game files. Older single-game folders still work for
   that game. Return to another game via the map, not just its tab.
6. Switching tabs alone is not an LSP edit. For explicit focus, use the **Map** tab
   in the dock, or run a Zed task with the command below. `$ZED_FILE` and
   `$ZED_WORKTREE_ROOT` are Zed **task** variables, not ordinary shell variables.

```sh
cd "$ZED_WORKTREE_ROOT" && lean4game focus "$ZED_FILE"
```

The first client hosts the coordinator until the last client leaves. Close
both before rebuilding the companion. Completion includes permitted tactics
even when the game hides them in the inventory. Hidden theorems and definitions stay hidden. Local completion and hover use the nested goal
when the checked text matches the buffer. While edits are pending they fall
back to the last matching grouped proof step.

### Inspect the proof at the cursor

With **Goals** selected, move the caret between tactics in the active proof.
The language server uses Zed’s `textDocument/documentHighlight` requests as
cursor updates, not hover or mouse motion. This is best effort: Zed may
coalesce rapid motion or skip requests for selections. Press `[` / `]` in
the terminal to inspect tactics without Zed. A blank line between tactics
selects the next tactic’s input; a blank line at EOF shows the final state.
Press `P` to keep a snapshot for comparison or `o` to toggle the outline.
Use a current server image and restart both the terminal and language server
after upgrading the CLI. Cursor movement is local, not a new proof check.

## Game-aware highlighting

In Zed settings, add this entry under `languages` and restart the Lean4Game
language server. Zed defaults to syntax-only highlighting.

```json
{
  "languages": {
    "LeanGame": { "semantic_tokens": "combined" }
  }
}
```

Tree-sitter handles comments, strings and base syntax. Once a level is checked,
the language server highlights tactic names from that level's completion
inventory, including game-specific names. It uses your current buffer and the
level data already returned for the proof; coloring does not issue another
proof check. Highlighting a name is not confirmation that the proof is valid.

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

After `Space g`, press `1` / `2` / `3` for Goals / Inventory / Map,
`4` to jump to the guide within Goals, `g` for the game map, `a` to pin,
`o` for the outline, `t` to cycle, `n` / `p` for next / previous, `i` for a
hint, `r` to retry, or `0` for help. Use `h j k l` after the same prefix to move, `Enter` to select,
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

In a registered `.leangame` proof, type an exact Lean abbreviation and press
**Space** to expand it and keep the space. For example, `\N` → ℕ, `\forall` → ∀,
`\<` → ⟨, `\<=` → ≤, `\<-` → ← and `\<->` → ↔. Ordinary input like `rw` and
unknown abbreviations are unchanged. This uses Zed's `use_on_type_format`
(enabled by default), not a Space key binding.

**Tab** or **Enter** still accepts the highlighted completion. For `\<>`, use
completion to place the cursor inside ⟨⟩; Space inserts the pair followed by a
space. Use **editor: show completions** if automatic suggestions are off.
Symbol lookup is local and doesn't wait for the proof checker.

## Build from source (optional)

With the CLI already installed, build just the extension from the repository
root. Quit Zed and select the appropriate installation directory:

```sh
package=$(mktemp -d)
docker build --output "type=local,dest=$package" zed
case $(uname -s) in
  Darwin) data="$HOME/Library/Application Support/Zed" ;;
  Linux) data="${XDG_DATA_HOME:-$HOME/.local/share}/zed" ;;
esac
installed="$data/extensions/installed/lean4game"
mkdir -p "$(dirname "$installed")"
mkdir "$installed" && cp -R "$package/." "$installed/"
```

The Docker build compiles both WASM modules and tests the grammar with the
packaged highlight query. Don't use **Install Dev Extension** for this build.
