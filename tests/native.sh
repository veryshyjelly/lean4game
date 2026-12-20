#!/bin/bash
# Inside the TestGame image. Run the same fixture against either backend.
set -euo pipefail
export LEAN4GAME_TEST_GAME=true NODE_ENV=development HOST=127.0.0.1 PORT=8000
if [[ $# == 0 ]]; then set -- node server/dist/index.js; fi
"$@" & pid=$!
trap 'kill "$pid" 2>/dev/null || :' EXIT
export HOME=$(mktemp -d)
export PATH="/tmp:$PATH"
server=http://127.0.0.1:8000
lean4game config --server "$server"
for i in {1..100}; do
  kill -0 "$pid"
  if lean4game ls 2>/dev/null | grep -qx testgame; then break; fi
  sleep .05
done
[[ $(lean4game ls) == testgame ]]
lean4game open testgame --no-editor
lib=$HOME/Lean4GameProofs
proof=testgame/HelloWorld/01_proof_api_fixture.leangame
grep -q '^-- Level 1' "$lib/$proof"
echo 'rw [g]' >>"$lib/$proof"
# Both directions: Node checks the Rust pin and rewrites it, then Rust reopens it.
[[ $(node cli/src/cli.ts open testgame "$lib" --library --server "$server") == "$proof" ]]
lean4game open testgame --no-editor
grep -Fxq 'rw [g]' "$lib/$proof"
