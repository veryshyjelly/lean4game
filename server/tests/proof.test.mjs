import assert from 'node:assert/strict'
import test from 'node:test'

import { parseProof } from '@lean4game/shared/proof'

test('Raw text keeps source positions across nested tactics and blank lines', () => {
  const nested = '      exact /- 😀 -/ missing  '
  const raw = ['', '    have h := by', ' ', nested, '  exact h', ''].join('\r\n')
  const { steps, sourcePosition } = parseProof(raw)
  assert.deepEqual(steps, ['have h := by\n  exact /- 😀 -/ missing', 'exact h'])
  assert.deepEqual(sourcePosition(0, 0), { line: 1, character: 4 })
  assert.deepEqual(sourcePosition(1, 19), {
    line: 3,
    character: nested.indexOf('missing'),
  })
  assert.deepEqual(sourcePosition(2, 100), { line: 4, character: 9 })
  assert.equal(sourcePosition(3, 0), undefined)
})

test('an empty proof has no source position', () => {
  const { steps, sourcePosition } = parseProof(' \r\n\t')
  assert.deepEqual(steps, [])
  assert.equal(sourcePosition(0, 0), undefined)
})
