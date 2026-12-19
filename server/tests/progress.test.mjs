import assert from 'node:assert/strict'
import test from 'node:test'

import {
  earnsCompletion,
  inventoryForCheck,
  levelRewards,
  mergeInventory,
} from '@lean4game/shared/progress'
import { migrateProgress, parseGameProgress } from '@lean4game/shared/saves'

test('legacy saves migrate without browser storage and round trip', () => {
  const games = {
    'g/A/B': {
      data: { World: { 1: { code: '  have h := by\r\n    simp\n  exact h' } } },
    },
  }
  const migrated = migrateProgress({ games })
  const game = migrated.games['g/a/b']
  assert.deepEqual(game.data.World[1].proof, [
    'have h := by\n  simp',
    'exact h',
  ])
  assert.equal(game.difficulty, 2)
  assert.deepEqual(parseGameProgress(JSON.stringify(game)), { progress: game })
  assert.equal(migrateProgress(migrated), undefined)
})

test('warnings and stale results do not grant permanent completion', () => {
  assert.equal(
    earnsCompletion({ completed: false, completedWithWarnings: true }, true),
    false,
  )
  assert.equal(earnsCompletion({ completed: true }, false), false)
  assert.equal(earnsCompletion({ completed: true }, true), true)
})

test('unlock rewards once without rechecking for the current statement', () => {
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
  assert.deepEqual(inventoryForCheck(level, inventory), ['simp'])
})
