# Lean4Game companion

The companion opens a prebuilt game as ordinary proof files. `check` submits one
saved proof to the selected server. It does not need a local Lean installation,
a browser session or a particular editor. Automatic checking on save, the
interactive terminal and LSP are not implemented yet.

## Try it with Docker

From the repository root, use a **dedicated directory outside this checkout**.
The following example assumes the TestGame preview is already listening on the
Mac's port 8000. TestGame is a fixture, not part of every game catalog.

```sh
docker compose build companion
mkdir -p "$HOME/Lean4GameProofs/testgame"
play() {
  docker compose run --rm -v "$HOME/Lean4GameProofs/testgame:/app/proofs" companion "$@"
}
play open test/testgame --server http://host.docker.internal:8000
play check HelloWorld/01.leangame
```

The empty proof shows the hypotheses, goal and public hint. Open
`~/Lean4GameProofs/testgame/HelloWorld/01.leangame` in your editor, enter just
these tactics and save:

```lean
rw [g]
rw [h]
```

Run `play check HelloWorld/01.leangame` again. A solved proof prints
`Completed`. Exit codes: 0 for success, 1 for an incomplete or warning-only
proof and 2 for command, workspace or transport errors. Each invocation opens
and closes its own Lean session. Use `play check HelloWorld/02.leangame` to
switch to the second level.

## Files and trust

- Choose the server explicitly. For another deployment, substitute its HTTPS
  server root and `owner/repository`, and use a different proof directory.
  `open` only requests metadata. `check` sends the selected proof, its level,
  inventory and difficulty, not the rest of the folder.
- `open` records the game and level mapping in `.lean4game/manifest.json`.
  Repeating it adds missing files without replacing solutions. Unrelated files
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
