# Lean4Game CLI

The CLI opens a prebuilt game as ordinary proof files. `check` submits one
saved proof to the selected server. It does not need a local Lean installation
or a particular editor. `tui` follows saves in a persistent
terminal. `lsp` provides game-aware language support over stdio. For highlighting
and automatic startup, use the [Zed extension](../zed/README.md) or the bundled
[Neovim plugin](#neovim).

## Install

Use the [one-line installer](../README.md#play-locally) to start the local server
and install the CLI and Zed extension. Add `--no-zed` as shown there to skip Zed.

For a **standalone client**, [clone the repository](../README.md#standalone-client-from-source)
and run `./install.sh` at its root. Docker builds the native CLI, terminal,
language server and Neovim plugin without the game server. Quit Zed and use
`./install.sh --zed` to include its extension. Supports Apple Silicon (macOS 13+)
and Linux x86-64 or ARM64 with glibc.

Alternatively, install from a running container without downloading anything else:

```sh
kit=$(mktemp -d)
docker cp lean4game:/opt/lean4game/. "$kit/"
sh "$kit/install.sh"             # or: sh "$kit/install.sh" --zed (quit Zed first)
export PATH="$HOME/.local/bin:$PATH"
lean4game ls
```

The local server needs Docker, the client itself does not. If you already have
access to a trusted server, set `lean4game config --server https://your-server`
before opening your first game.

Keep that PATH entry in your shell profile. The installer writes `lean4game`
and the compatibility link `lean4game-lsp` to `~/.local/bin`. Set `PREFIX` to
change the install prefix. Configuration, proof files and progress are outside
the installation.

## Upgrade the client

```sh
lean4game upgrade --check         # GitHub metadata only
lean4game upgrade --check --json  # current, latest, updated, backup
lean4game upgrade                 # install if the release tag differs
```

Save your edits and close the editor and dock before upgrading. The updater
uses the latest GitHub Release, **not** the configured proof server. It downloads
`SHA256SUMS` and the native archive from the same build tag over HTTPS, checks
the checksum and GitHub asset digests when supplied, and runs the staged
client’s `--version` before replacing anything. Checksums verify integrity,
not an independent publisher signature. Only installer-managed copies with
the `lean4game-lsp` link and bundled plugin are eligible.

The previous `lean4game` and `nvim/` are kept together in the printed
`<prefix>/share/lean4game/backup-*` directory. To roll back, close the editor
and dock, move the new `nvim/` aside, then restore those two items to
`<prefix>/bin/lean4game` and `<prefix>/share/lean4game/nvim/`. The existing
LSP link continues to point at the CLI. Keep custom mappings in your own
Neovim config, not in the managed plugin directory.

Restart clients afterwards. This does **not** update Docker or Zed. For an
older CLI without `upgrade`, rerun [the installer](#install) once. See
[local server maintenance](../doc/server/setup.md#manage-a-local-server) to update Docker.

## Diagnose an installation

```sh
lean4game doctor                         # check your setup and /api/games
lean4game doctor --offline               # no network requests
lean4game doctor --server https://your-server --json
```

Checks the running binary, PATH, optional editors and plugin, proof library
and trust directory. From inside a game, also validates the manifest against
its trust record and asks an existing coordinator whether the editor or dock
is connected. Only one editor can attach per workspace. Save and close the old
editor before switching. No helper is started and no proof text is read.

The server check uses `--server`, then the trusted current game’s server, then
the configured default. It times out after five seconds, validates game names
and checks the current game is listed. It does not test Lean or submit proofs.
Exit status is 0 for passing checks (including optional warnings), 1 for
failed checks, 2 for usage or startup errors. JSON reports contain `ok` and
`checks` (`name`, `status`, `detail`). Review paths and URLs before sharing.

## Browse and open games from anywhere

```sh
lean4game open                     # game map → Zed
lean4game open --editor nvim       # game map → Neovim with the dock
lean4game                          # terminal dock; pick a game outside a workspace
lean4game ls                       # one short name per line
lean4game open nng4                # skip the picker and resume directly
lean4game open nng4 --no-editor
lean4game config                   # show current settings
lean4game config --workspace "$HOME/Math Proofs"
lean4game config --server http://127.0.0.1:8000
```

The **game map** connects games on your server with suggested learning paths,
not prerequisites. You can start anywhere. Each game shows your saved level
count. The selected game's title and world count appear below the map.
Games without a suggested path are listed separately.

Use `↑` / `↓` to follow paths, `←` / `→` to change branches, or `/` to search
by title or ID. Click a game or press Enter to open it. Esc clears a search or
goes back. Browsing alone doesn't create proof folders or run Lean. Each library
remembers its last selection.

From a game, press **g** or click **‹ Games** on the Map tab. Choose a game
to resume that game's proof and browse its worlds. Choose a world to see its
levels (single-world games go straight to levels). Press **1** for Goals.
Use the map to switch back to an earlier game before editing its proofs. Proofs,
inventory, hints and unlocks are local to each game. Switching uses one Lean
session at a time; a game already running elsewhere isn't taken over.

See the [bundled game index](../catalog/README.md) for IDs and sources.
Use `proofs` for Reintroduction to Proofs and `proofs-verbose` for its Verbose variant.
Reopening a renamed game reuses its trusted proof folder in place.

The defaults are `~/Lean4GameProofs` and `http://127.0.0.1:8000`. Use the short
name from `ls`. Changing the library base does not move existing proofs.
`config` (also `configure`) stores defaults under `$XDG_CONFIG_HOME/lean4game`
or `~/.config/lean4game`.

- `config --server URL` sets the default for `ls` and `open`. Reopen a game
  to apply it. `ls --server URL` just queries the catalog.
- `open nng4 --server URL` switches the existing NNG workspace without changing
  the default. `check`, the terminal and the editor use the last successfully
  opened server. Run `open nng4` to return to the default.
- Switching starts a new Lean session for the active proof, including unsaved
  edits. If the new server cannot load the game, the previous selection remains.
  Use a separate `--workspace` if two unrelated games share a short name.

The map uses the current game's library and server. A game pinned to another
server requires an explicit `open GAME --server URL`; browsing cannot redirect
an existing workspace. Use `lean4game open` to pick from the configured server.

Run `lean4game` in the opened project's terminal to play. If the `zed` command
is unavailable, open the library and starting proof in your preferred editor.
Only open games on servers you trust: live proof checks send unsaved edits.

## Neovim

The CLI installer includes a Neovim 0.10+ plugin. It does not change your
Neovim configuration. To use it from any session, add this to `init.lua`:

```lua
vim.opt.runtimepath:prepend(vim.fn.expand('~/.local/share/lean4game/nvim'))
```

Use `$PREFIX/share/lean4game/nvim` for a custom installation or point to
`cli/nvim` in a checkout with a matching CLI. For lazy.nvim, use this **instead**:

```lua
{
  dir = vim.fn.expand('~/.local/share/lean4game/nvim'),
  name = 'lean4game.nvim',
  main = 'lean4game',
  opts = {},
}
```

Run `:LeanGameOpen` for a picker or `:LeanGameOpen nng4` to play directly.
From a proof with a running dock, `:LeanGameOpen` or `:LeanGame games` focuses
the game map. Selecting another game reuses the proof window and terminal,
keeping unsaved buffers in memory. Without a dock, the plugin uses `vim.ui.select`.
Opening a registered `.leangame` file also attaches automatically. The plugin
uses the CLI's workspace and server settings, verifies proof registration,
and leaves `.lean` files alone. It starts the game LSP and runs `lean4game tui`
in a terminal split on the right (below on narrow screens). They share one
player. **Unsaved proof edits go to your selected server**; save to record
progress. Only open games on servers you trust.

For optional settings, add this after the runtime path line (or put the same
table in `opts` above). Shown values are the defaults:

```lua
require('lean4game').setup({
  cli = 'lean4game',   -- or an absolute path to the executable
  layout = 'auto',     -- 'right' or 'bottom' to force a split direction
  auto_dock = true,    -- false to wait for :LeanGame
  completion = 'auto', -- 'blink', 'cmp' or 'native' to force a provider
  picker = 'auto',     -- 'snacks', 'telescope' or 'native' (vim.ui.select)
  inline_goals = true, -- preview the goal on the cursor line
  unicode = true,      -- false to disable symbol expansion on Space
  keymaps = true,      -- false to disable all mappings, including Space
})
```

`lean4game open nng4 --editor nvim` still starts a new Neovim session using
the same plugin, even if you haven't put it on your runtime path.

Edit in the proof pane. Inline text shows the goal **before** the tactic at
your cursor, or the current target off a tactic. It uses the same replay as
the dock, even with `auto_dock = false`. `:LeanGame inline` toggles previews
in this buffer. Moving the cursor does not send another proof check.
In insert mode, type `\forall`, `\N` or `\<=` followed by Space for `∀`, `ℕ`
or `≤`. Expansion is local, leaves the space in place, and respects existing
Space mappings. Use `Ctrl-X Ctrl-O` for completion and `K` for hover.

In Insert mode, `Ctrl-X Ctrl-G` requests game completions: local hypotheses,
unlocked tactics and theorems, and Lean symbols. With an already loaded
**blink.cmp** (LSP provider) or **nvim-cmp** with **cmp-nvim-lsp**, this uses
your menu and snippets, e.g. `rw []` with the cursor inside. Otherwise it
uses the built-in omnifunc. `auto` prefers blink if both are loaded. No
second source, client, or global completion setup is needed. Your other
completion providers still work during normal typing. For a custom Insert
mapping use `require('lean4game').complete` in a proof buffer.

Type `.` after a term to complete its fields. For `h : P ∧ Q`, type `h.`
to see `left` and `right`, or `h.ri` to narrow the list to `right`. For an
iff proof try `.mp` or `.mpr`; for an equality try `.symm`. This also works
on chains (`h.left.`) and applied theorems (`(Nat.add_comm a b).`). If your
menu doesn't open automatically, press `Ctrl-X Ctrl-G`. Accept using your
usual completion binding; the plugin doesn't remap Tab.

The game server supplies these suggestions with the current proof check.
They include structure fields, common proof methods, and applicable unlocked
inventory entries, not every declaration in Mathlib. Both the server and
CLI need field-completion support. Namespace completion like `Nat.` still
works with older servers.

`:LeanGame statement` opens the level theorem in a floating window. Use `K`
on an unlocked theorem for its documentation. `:LeanGame hints` previews the
current step's public and previously revealed hints without spending one.
`:LeanGame hint` reveals **one** more if available, only on a saved proof.
Hints follow the current proof step, not the tactic under inspection.

For level and goal counts in your statusline, use the cached component. It
returns an empty string outside attached proofs. An unsaved solution says
“Solved · save to finish”; only a successful save shows “✓ Completed”.

```lua
-- Built-in statusline: include this expression in your existing layout.
vim.opt.statusline:append([[ %{v:lua.require'lean4game'.statusline()}]])
-- Or add require('lean4game').statusline to a lualine section.
```

Use `:LeanGame levels` to pick a level in the current game. `›` marks the
current proof, `✓` a completed level, and `[locked]` an unmet prerequisite.
`auto` prefers a loaded Snacks picker, then Telescope, then `vim.ui.select`.
Set `picker` explicitly to use a lazy-loaded plugin. Unavailable backends
fall back to `vim.ui.select`. The CLI checks unlocks again on selection.
The picker and `:LeanGame next` / `:LeanGame previous` work with the dock
closed. They switch buffers in the proof window without saving your edits.

From a proof, `:LeanGame` opens or focuses the dock. Use
`:LeanGame toggle` to hide or restore it without stopping the terminal.
`:LeanGame inventory` and `:LeanGame next` send actions without changing
focus. Tab completes the available actions. In terminal mode, press `Ctrl-G`
to return, `n` to open the next unlocked proof, or `q` to close the dock.
Use `:qa` to quit Neovim after saving.

These normal-mode shortcuts are local to proof buffers. Replace `\` with your
`<LocalLeader>` if you've set one:

| Keys | Action |
| --- | --- |
| `\gs` / `\gH` | Show level statement / preview visible hints |
| `\gi` | Toggle inline goals |
| `\gd` / `\gt` | Focus or reopen the dock / toggle visibility |
| `\g1` / `\g2` / `\g3` | Goals / Inventory / Map without leaving the proof |
| `\g4` | Jump to the level guide within Goals |
| `\gg` | Pick a game |
| `\gl` | Pick a level in this game |
| `\gn` / `\gp` | Next / previous level |
| `\gh` / `\go` / `\ga` | Reveal a hint / toggle outline / pin or clear a snapshot |
| `\gr` | Retry a failed check |

## Try the development fixture

If you have a TestGame preview running locally on port 8000, try:

```sh
lean4game open testgame --server http://127.0.0.1:8000
```

TestGame is not part of the published image. Run `lean4game` inside the
printed game folder. Open the starting file in your editor, enter just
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
Without an editor integration the player follows the last saved proof, not tab switches. Keep one
terminal active per workspace. Run `lean4game` anywhere inside the generated
workspace. The launcher also accepts `lean4game focus HelloWorld/01.leangame` and
`lean4game check HelloWorld/01.leangame` for older numeric workspaces. Use the actual workspace-relative filenames for new games.

### Interactive dock

Click **Goals**, **Inventory** or **Map**, or press `1`–`3`. Tab cycles through them.
Scroll with the wheel or arrow keys. Click a list item or press Enter to
open it. Esc goes back one step.

- **Goals** shows the hypotheses and goals **before** the selected tactic,
  then what changed. For example, placing the cursor on `rw [h]` inside a
  `have … := by` block shows the inner target, the rewrite result and the
  enclosing goal. On a `·` or `.` bullet, you see just the focused case.
  A trailing unfinished `by` or bullet shows the remaining work without an
  “unsolved goals” error. Starting the next case before finishing the previous
  one still reports an error. The completion badge refers to the entire proof.
  `[` / `]` inspect the previous / next tactic locally; moving the cursor
  in Zed or Neovim resumes following it. Press `o` to toggle the nested outline and
  `P` to pin or clear a snapshot. Pins survive edits, not level changes.
  Cursor movement, browsing and pinning do not submit new proof checks.
  Outside the proof or without cursor updates, the dock shows the current
  checked state. With older servers or an unavailable trace the outline
  shows grouped source steps instead of individual tactic states.

  The **level guide** sits below the proof on the same page. Scroll down or
  press `4` to jump to the introduction and visible hints. Press `1` to return
  to the top. `h` reveals one more hint for the current **saved** proof step,
  not the historical tactic under the cursor. The conclusion and unlocks appear
  after you save a completed proof.
- **Map**: press `g` from any tab or click **‹ Games** on the map to switch games.
  Within a game, the world map draws paths from prerequisites down to the worlds they unlock.
  Follow a path with `↑` / `↓` or change branches with `←` / `→`. Click a
  world or press Enter to see its levels. `✓` means complete, `◉` active,
  `◇` open and `○` locked. At `╳` the paths cross without joining; follow
  each path straight through. In a narrow pane, **Focus** shows nearby paths
  and keeps the other worlds accessible. Single-world games open their
  level list directly.
- **Inventory** groups tactics, theorems and definitions. Press `/` to
  search available items by name, symbol, statement, category, tactic summary
  or documentation. Try `rewrite equality`, `a + b` or `∣`. Use several words
  in any order to narrow the list. Name matches come first, followed by
  relevance-ranked results with excerpts for documentation matches.
  Documentation loads in the background on first search and stays in memory
  for this terminal session. If you see **partial docs**, press `/` again after
  leaving search to retry missing items. Enter accepts the filter; Esc clears
  it. Click a name or its statement, or press Enter on the selected item,
  to open its documentation. Esc returns to the filtered list.

Click **Help** (`?`) to see shortcuts. After saving a completed proof, click
**Next** (`n`). At forks choose a world. `p` goes back within a world,
`r` retries and `q` quits.

The terminal renders `$…$` and `$$…$$` in guides, titles and inventory docs
as Unicode math using [techxt](https://docs.rs/techxt/). For example,
`$\forall x \in \mathbb{R}, x^2 \geq 0$` becomes `∀x ∈ ℝ, x² ≥ 0`.
This is text rendering, not full TeX typesetting. Formulas that report a
conversion problem stay readable as source. Lean signatures, proofs and
Markdown code spans stay literal.

Selecting a level creates its proof if needed. With an attached editor that
supports LSP `window/showDocument`, navigation requests that tab. Otherwise
open the corresponding proof file manually. Restarting `lean4game` follows the live editor
session if present, otherwise restores the last eligible terminal proof and
rechecks it. The last path lives under `~/.lean4game`.

Mouse controls require a terminal that forwards SGR mouse reports.

### Line commands (piped input or `TERM=dumb`)

| Command | Effect |
| --- | --- |
| `games` / `game NAME` | List games or switch to another game on this server. |
| `levels` | Show numbered files, current focus and completed levels. |
| `focus 2` or `focus HelloWorld/02.leangame` | Change focus without editing. |
| `inventory` or `inventory rw` | List or search available tactics, definitions and theorems. |
| `help` or `?` | List commands. Press Enter to return to the proof. |
| `intro` | Read the full introduction. |
| `next` or `prev` | Follow unlocked successors or go back within a world. At forks use `focus` to choose. |
| `hint` | Reveal one more authored hint for this step, if available. |
| `retry` | Recheck after a server or connection failure. |
| `quit` | Stop watching; the last client closes the Lean session. |

From a second shell in the game folder, `lean4game focus HelloWorld/02.leangame`
asks the running terminal to switch through a private Unix socket. The path is
relative to the proof workspace. A leading `./` is optional. No Zed extension is required.

For a single check instead of a persistent terminal, use
`lean4game check HelloWorld/01.leangame`. Exit codes: 0 for success, 1 for an
incomplete or warning-only proof and 2 for command, workspace or transport
errors. Each one-shot invocation opens and closes its own Lean session.

## Editor discovery

`lean4game ls --json` prints a JSON array of game IDs.
`lean4game open GAME --json` creates or resumes the workspace without launching
an editor. `lean4game inspect FILE` verifies an existing, registered proof
against the pinned manifest offline, without opening a player session. On
success both print one JSON object: `root` and `proof` are absolute paths,
and `files` lists the registered workspace-relative proof paths (including
levels not yet materialized). Errors go to stderr and exit with status 2.

## Language server

After running `lean4game open`, configure the LSP client to pass the absolute
proof library root (recommended for game switching) or an individual game root:

```sh
lean4game lsp "$HOME/Lean4GameProofs"
```

This speaks LSP, not an interactive shell. Configure the client for
`.leangame` only, with full document sync. Only registered paths are submitted.
**Unsaved text is sent to the selected server** for live checks. Save the
matching proof to record progress and unlock items. The terminal follows the
latest proof edit. The Neovim plugin also sends `lean4game/didFocus` with
`{textDocument: {uri}}` on entry to an open proof. Other clients can use
`lean4game focus` when switching tabs without editing.

Completion uses the available inventory and hypotheses from matching preceding
steps, not type-directed Lean elaboration. Clients supporting snippets get
placeholders from tactic templates. Hover shows local types or game docs.
Lean supplies the severity and message of each diagnostic. Editors can set
`capabilities.experimental.lean4gameSpaceAliases` to `true` in `initialize`
to receive the plain-text abbreviation map under the same capability key.
Other clients can use standard `textDocument/onTypeFormatting` for Space.

One editor and one terminal can share a workspace. The first process hosts
the coordinator, so it can remain running after its client quits until the
other client disconnects. Do not force-stop the host while playing.

## Files and trust

- `open` fetches the game graph and creates the resume proof if needed.
  `check`, `tui` and `lsp` send the selected proof, its level,
  inventory and difficulty, not the rest of the folder.
- `open` records the game and level mapping in `.lean4game/manifest.json`.
  Reopening preserves existing paths and solutions for matching worlds and
  level numbers. Unrelated files are not adopted. Restore a renamed proof to its original path to check it.
- `~/.lean4game` holds a separate trusted copy, the last game ID for each library
  and local session sockets. A changed
  manifest, moved workspace or lost trust record may require opening a fresh
  directory and copying your own proofs and progress into it. Do not copy a
  manifest from another workspace. Older Docker installs used a separate volume; those trust records do not transfer automatically.
- `.lean4game/progress.json` uses the shared single-game export format. It is
  local to the workspace.
  A check never rewrites the proof file. Avoid running simultaneous checks in
  the same workspace; a busy save lock fails rather than overwriting progress.

## Developer builds

Build a Linux archive for the Docker builder's CPU, outside the checkout:

```sh
docker build --target archive --output "type=local,dest=$HOME/Downloads" .
```

A Linux ARM64 build is not a macOS executable. See [development](../doc/development.md)
for Docker tests and the trusted local fixture.

Cross-build for **macOS 13+ on Apple Silicon** using Docker. The checked-in
linker stub describes the system iconv ABI; no Apple SDK is packaged:

```sh
docker build --target archive-darwin \
  --secret id=iconv,src=cli/package/iconv.tbd \
  --output "type=local,dest=$HOME/Downloads" .
```

The macOS build is ad-hoc signed, not notarized. Cross-compilation doesn't test
macOS execution. The installer checks `--version` before replacing the binary.
