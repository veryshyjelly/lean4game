import assert from 'node:assert/strict'
import test from 'node:test'

import { navigation } from '@lean4game/shared/navigation'
const files = ['Join', 'B', 'A', 'Start'].map(world => ({ world, level: 1 }))
const edges = [
  ['Start', 'A'],
  ['Start', 'B'],
  ['A', 'Join'],
  ['B', 'Join'],
]
const progress = (...solved) => ({
  difficulty: 2,
  data: Object.fromEntries(solved.map(id => [id, { 1: { completed: true } }])),
})
test('forks never depend on file order, joins require all predecessors', () => {
  const [join, b, a, start] = files
  const map = (...ids) => navigation(files, edges, progress(...ids))
  assert.equal(map().worlds[0].id, 'Start')
  assert.deepEqual(map().successors(start), [])
  assert.deepEqual(map('Start').successors(start), [a, b])
  assert.equal(map('Start', 'A').available(join), false)
  assert.deepEqual(map('Start', 'A').successors(a), [b])
  assert.deepEqual(map('Start', 'A', 'B').successors(b), [join])
  assert.deepEqual(map('Start', 'A', 'B', 'Join').successors(join), [])
})
test('relaxed play allows skips; strict play permits revisits but not skipping a level', () => {
  const last = { world: 'Start', level: 2 }
  for (const difficulty of [0, 1, 2]) {
    const map = navigation([...files, last], edges, {
      ...progress(),
      difficulty,
    })
    assert.equal(map.available(last), difficulty < 2)
    assert.equal(map.available(files[0]), difficulty < 2)
  }
  assert.ok(navigation(files, edges, progress('Join')).available(files[0]))
})
