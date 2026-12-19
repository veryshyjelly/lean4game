import assert from 'node:assert/strict'
import test from 'node:test'

import { symbolCompletions } from '../src/symbols.ts'

function complete(input, snippets = true) {
  return symbolCompletions(input, { line: 0, character: input.length }, snippets)
}

test('Lean aliases prioritize exact input, including punctuation and uppercase', () => {
  for (const [alias, symbol] of Object.entries({
    N: 'ℕ', nat: 'ℕ', alpha: 'α', forall: '∀', dvd: '∣', '<=': '≤',
    '->': '→', '<->': '↔', '^2': '²',
  })) {
    const { items } = complete(`\\${alias}`)
    assert.equal(items[0].textEdit.newText, symbol)
    assert.equal(items[0].filterText, `\\${alias}`)
  }
  assert.ok(complete('\\').items.length <= 40)
  assert.equal(complete('rw'), undefined)
  assert.equal(complete('\\alpha rw'), undefined)
})

test('paired symbols use a snippet cursor only when supported', () => {
  const pair = complete('\\<>').items[0]
  assert.equal(pair.textEdit.newText, '⟨$0⟩')
  assert.equal(pair.insertTextFormat, 2)
  assert.equal(complete('\\<>', false).items[0].textEdit.newText, '⟨⟩')
})
