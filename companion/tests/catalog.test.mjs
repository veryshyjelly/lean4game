import assert from 'node:assert/strict'
import test from 'node:test'

import { catalog, resolveGame } from '../src/catalog.ts'
const games = [
  { owner: 'alice', repo: 'numbers', tile: { title: 'Numbers', levels: 20 } },
  { owner: 'bob', repo: 'numbers', tile: null },
  { owner: 'bob', repo: 'sets', tile: { title: '[Game] Title', levels: 1 } },
]
test('catalog lists all IDs even without translated metadata', () => {
  const text = catalog(games)
  assert.match(text, /alice\/numbers +20 levels +Numbers/)
  assert.match(text, /bob\/numbers/)
  assert.match(text, /bob\/sets/)
  assert.doesNotMatch(text, /\[Game\]/)
  assert.match(catalog([]), /No games/)
})
test('short names require an unambiguous match', () => {
  assert.equal(resolveGame(games, 'sets'), 'bob/sets')
  assert.throws(
    () => resolveGame(games, 'numbers'),
    /alice\/numbers, bob\/numbers/,
  )
  assert.throws(() => resolveGame(games, 'missing'), /Unknown game/)
})
