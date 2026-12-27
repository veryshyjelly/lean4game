#!/bin/bash
# Exercise the two native executables in the isolated TestGame image.
set -euo pipefail
export LEAN4GAME_TEST_GAME=true NODE_ENV=development HOST=127.0.0.1 PORT=8000
export LEAN_MAX_SESSIONS=1 LEAN4GAME_METRICS=true
lean4game-server & pid=$!
trap 'kill "$pid" 2>/dev/null || :' EXIT
export HOME=$(mktemp -d)
server=http://127.0.0.1:8000
lean4game config | grep -Fq "$server" # Fresh installs must stay on loopback.

for i in {1..100}; do
  kill -0 "$pid"
  if lean4game ls 2>/dev/null | grep -qx testgame; then break; fi
  sleep .05
done
[[ $(lean4game ls) == testgame ]]
node tests/native-api.mjs
node tests/native-inspect.mjs
node tests/native-doctor.mjs
lean4game open testgame --no-editor
lib=$HOME/Lean4GameProofs
proof=testgame/HelloWorld/01_proof_api_fixture.leangame
grep -q '^-- Level 1' "$lib/$proof"
echo 'rw [g]' >>"$lib/$proof"
# Re-opening a trusted workspace must preserve existing proof text.
lean4game open testgame --no-editor
grep -Fxq 'rw [g]' "$lib/$proof"
cd "$lib/testgame"
f=${proof#*/}
exitcode=0
lean4game check "$f" >"$HOME/partial" || exitcode=$?
[[ $exitcode == 1 ]]
grep -Fq '⊢ x + x = 4' "$HOME/partial"
cp .lean4game/progress.json "$HOME/partial-save"
node /app/tests/native-editor.mjs --editor-first
echo 'rw [g]' > "$f"
cp "$HOME/partial-save" .lean4game/progress.json
node /app/tests/native-editor.mjs
lean4game check "$f" | grep -qx Completed
node --input-type=module <<'JS'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const progress = JSON.parse(readFileSync('.lean4game/progress.json','utf8'))
assert.equal(progress.data.HelloWorld[1].completed,true)
assert.deepEqual(progress.data.HelloWorld[1].proof,['rw [g]','rw [h]'])
for(const item of ['rw','Nat.add_comm']) assert.ok(progress.inventory.includes(item))
JS
# The terminal remembered level one, even though it was solved.
lean4game open testgame --no-editor | grep -F "$f"
node /app/tests/native-terminal.mjs
lean4game open testgame --no-editor | grep -F 'HelloWorld/02_'
node /app/tests/native-dock.mjs
cd /app
bash tests/native-nvim.sh

node tests/native-games.mjs
