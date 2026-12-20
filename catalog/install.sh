#!/bin/bash
# Run unprivileged during image assembly. Never run the old image's server or scripts.
set -euo pipefail
[[ $1 == arm64 ]] || exit 0
cd /app/server/bundled-games
repo=veryshyjelly/lean4game
# Data-only layers from the ARM64 catalog image, manifest
# sha256:2921f35dec4b9d2c3e65ac12a10921d75506af6ed8fc37b8a627605b33d222f2.
# Fetch just the two verified archives, not a second runtime and toolchain.
archive=$(mktemp)
stage=$(mktemp -d .legacy.XXXXXXXX)
trap 'rm -f "$archive"; rm -rf "$stage"' EXIT
for digest in \
  b18dcf47258113cafdab18c3a5feba652285e4e7592e9c2e600f2e9340fe36ac \
  1f9d12b0f47a15ccd662212cbcea5ce42b78cd7b6a98a568ea71daef4eb10b19
do
  token=$(curl -fsS --retry 3 "https://auth.docker.io/token?service=registry.docker.io&scope=repository:$repo:pull" |
    node -p 'JSON.parse(require("node:fs").readFileSync(0)).token')
  curl -fsSL --proto '=https' --retry 3 --retry-all-errors --max-time 1200 \
    -H "Authorization: Bearer $token" -o "$archive" \
    "https://registry-1.docker.io/v2/$repo/blobs/sha256:$digest"
  echo "$digest  $archive" | sha256sum -c -
  tar -xzf "$archive" -C "$stage" --no-same-owner --strip-components=3 app/server/games
  # The second layer supplies the dependency Git metadata needed by offline Lake.
done
# The pinned archives predate the flat layout. Merge both layers before moving games.
cp /catalog/community.json .
node --input-type=module - "$stage" <<'JS'
import assert from 'node:assert/strict'
import { existsSync, readFileSync, readdirSync, renameSync } from 'node:fs'
const aliases = new Map(Object.entries(JSON.parse(readFileSync('/catalog/aliases.json', 'utf8'))))
const read = file => readFileSync(file, 'utf8').trim()
const games = JSON.parse(read('community.json'))
assert.equal(games.length, 12)
assert.equal(new Set(games).size, games.length)
const stage = process.argv[2]
for (const parent of readdirSync(stage, { withFileTypes: true })) {
  assert(parent.isDirectory(), parent.name)
  const folder = `${stage}/${parent.name}`
  for (const entry of readdirSync(folder, { withFileTypes: true })) {
    const id = aliases.get(entry.name) ?? entry.name
    assert(entry.isDirectory() && games.includes(id) && !existsSync(id), `Unexpected or duplicate game: ${id}`)
    renameSync(`${folder}/${entry.name}`, id)
  }
}
for (const id of games) {
  assert.match(id, /^[a-z0-9-]+$/)
  assert.equal(read(`${id}/lean-toolchain`), read('/app/lean/lean-toolchain'), id)
  const data = `${id}/.lake/gamedata`
  assert.ok(JSON.parse(read(`${data}/game.json`)).title, id)
  assert.ok(readdirSync(data).some(name => /^level__.+__1\.json$/.test(name)), id)
}
JS
# Unseeded local developer builds retain the self-contained catalog.
if [[ -d /app/server/shared-lean ]]; then
  node /catalog/share.mjs catalog
fi
