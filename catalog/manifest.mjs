import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const read = path => JSON.parse(readFileSync(new URL(path, import.meta.url), 'utf8'))
const aliases = read('aliases.json')
export const games = read('games.json')
export const ids = games.map(game => game.id)

// IDs are also paths and Docker stage names. Reject duplicates before interpolation.
assert.deepEqual(ids, [...new Set(ids)].sort(), 'Expected sorted, unique game IDs')
for (const game of games) {
  const { id, source, revision, snapshot, license, dependencies, smoke, ...unknown } = game
  assert.deepEqual(Object.keys(unknown), [], `${id}: unknown catalog keys`)
  assert.match(id, /^[a-z0-9][a-z0-9-]*$/)
  assert(!Object.hasOwn(aliases, id) && !['testgame', 'compfiles-olympiad'].includes(id), id)
  assert.match(source, /^[\w-]+\/[\w-][\w.-]*$/)
  // Some adapted games arrived without Git history. Link the exact local import instead.
  if (snapshot !== undefined) {
    assert.equal(revision, undefined, id)
    assert.match(snapshot, /^[0-9a-f]{64}$/)
  } else assert.match(revision, /^[0-9a-f]{40}$/)
  assert.match(license, /^[a-zA-Z0-9.+-]+( (AND|OR) [a-zA-Z0-9.+-]+)*$/)
  assert(['engine', 'mathlib', 'verbose', 'cslib'].includes(dependencies), `${id}: unknown dependencies`)
  if (smoke !== undefined) {
    assert.deepEqual(Object.keys(smoke).sort(), ['tactics', 'world'], id)
    assert.match(smoke.world, /^[\p{L}\p{N}_'-]+$/u)
    assert(Array.isArray(smoke.tactics) && smoke.tactics.length > 0 &&
      smoke.tactics.every(t => typeof t === 'string' && t.trim()), `${id}: expected proof tactics`)
  }
}
for (const target of Object.values(aliases)) assert(ids.includes(target), `Missing alias target: ${target}`)
