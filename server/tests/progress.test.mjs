import assert from 'node:assert/strict'
import test from 'node:test'

import {
  earnsCompletion,
  levelRewards,
  mergeInventory,
} from '@lean4game/shared/progress'
import { parseGameProgress } from '@lean4game/shared/saves'

test('legacy proof text loads from a single game save and round trips', () => {
  const { progress: game } = parseGameProgress(JSON.stringify({
    data: { World: { 1: { code: '  have h := by\r\n    simp\n  exact h' } } },
  }))
  assert.deepEqual(game.data.World[1].proof, [
    'have h := by\n  simp',
    'exact h',
  ])
  assert.equal(game.difficulty, 2)
  assert.deepEqual(parseGameProgress(JSON.stringify(game)), { progress: game })
})

test('warnings and stale results do not grant permanent completion', () => {
  assert.equal(
    earnsCompletion({ completed: false, completedWithWarnings: true }, true),
    false,
  )
  assert.equal(earnsCompletion({ completed: true }, false), false)
  assert.equal(earnsCompletion({ completed: true }, true), true)
})

test('unlock rewards once including the current statement', () => {
  const level = {
    statementName: 'goal',
    tactics: [
      { name: 'rw', new: true },
      { name: 'simp', locked: true },
    ],
    theorems: [{ name: 'goal', locked: true }],
    definitions: [],
  }
  const inventory = mergeInventory(['simp', 'rw'], levelRewards(level))
  assert.deepEqual(inventory, ['simp', 'rw', 'goal'])
})
