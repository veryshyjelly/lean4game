import assert from 'node:assert/strict'
import test from 'node:test'

import { buildRunner } from '../dist/lean/runner.js'

test('Runner keeps multiline step boundaries and proof offsets', () => {
  const { content, proofStartLine, stepLines } = buildRunner('import A\n', 'G', {
    world: '世界',
    level: 1,
    difficulty: 2,
    inventory: ['rw', 'a"b'],
    tactics: ['have h := by\r\n  simp', ' ', 'exact h\n'],
  })
  const lines = content.split('\n')
  assert.equal(
    lines[proofStartLine - 1],
    'Runner "G" "世界" 1 (difficulty := 2) (inventory := ["rw", "a\\"b"]) := by',
  )
  assert.deepEqual(stepLines, [2, 1])
  assert.deepEqual(lines.slice(proofStartLine), [
    '  have h := by',
    '    simp',
    '  exact h',
    '',
  ])
})
