import assert from 'node:assert/strict'
import test from 'node:test'

import { navigation } from '@lean4game/shared/navigation'
import stringWidth from 'string-width'

import { worldMap } from '../src/world-map.ts'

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

function draw(ids, edges, width, selected = 0) {
  const { worlds } = navigation(
    ids.map(world => ({ world, level: 1 })),
    edges,
    progress(),
  )
  const map = worldMap(worlds, worlds[0].id, selected, width, s => s)
  const seen = new Set()
  for (const [y, line] of map.lines.entries()) {
    assert.ok(stringWidth(line) <= width, line)
    for (let x = 0; x < width; x++) {
      const hit = map.hit(x, y)
      if (hit !== undefined) seen.add(hit)
    }
  }
  assert.equal(seen.size, worlds.length)
  return map
}

test('navigate a diamond spatially, including Unicode labels and a long edge', () => {
  const ids = ['Start', '左', '右', 'Join', 'End']
  const links = [
    ['Start', '左'],
    ['Start', '右'],
    ['左', 'Join'],
    ['右', 'Join'],
    ['Join', 'End'],
    ['Start', 'End'],
  ]
  const left = draw(ids, links, 64, 1)
  assert.ok(left.full)
  assert.equal(left.move('right'), 2)
  assert.equal(left.move('up'), 0)
  assert.equal(left.move('down'), 3)
  assert.equal(left.move('left'), 1)
  assert.ok(draw(ids, links, 22).full)
})

test('wide forks, repeated joins and disconnected roots remain accessible at narrow widths', () => {
  const ids = ['Root', 'Other', 'A', 'B', 'C', 'D', 'E', 'Last']
  const edges = [
    ['Root', 'A'],
    ['Root', 'B'],
    ['Root', 'C'],
    ['A', 'D'],
    ['B', 'D'],
    ['B', 'E'],
    ['C', 'E'],
    ['D', 'Last'],
    ['E', 'Last'],
  ]
  for (const width of [15, 30, 76])
    for (let i = 0; i < ids.length; i++) draw(ids, edges, width, i)
  const local = draw(ids, edges, 15, 2)
  assert.equal(local.full, false)
  assert.ok(local.lines.includes('Other worlds'))
  assert.match(local.lines.join('\n'), /│/)
})
