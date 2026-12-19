import assert from 'node:assert/strict'
import test from 'node:test'

import { parseProof } from '@lean4game/shared/proof'

import { completions, hover } from '../src/language.ts'
import { question, parseDocument } from '../src/question.ts'

const text = 'intro α\nexact α'
const checked = {
  proof: parseProof(text),
  data: {
    tactics: [
      { name: 'rw', insert: 'rw [$,] at $_' },
      { name: 'skip', disabled: true },
      { name: 'secret', hidden: true },
    ],
    theorems: [
      { name: 'locked', locked: true },
      { name: 'earned', locked: true },
    ],
    definitions: [],
  },
  progress: { difficulty: 2, inventory: ['earned'] },
  result: {
    steps: [
      { goals: [] },
      { goals: [{ hyps: [{ names: ['α'], type: 'True' }] }] },
    ],
  },
}

test('only unrestricted mode bypasses locks; never suggest hidden or disabled items', () => {
  for (const difficulty of [0, 1, 2]) {
    const current = {
      ...checked,
      progress: { ...checked.progress, difficulty },
    }
    const items = completions(current, text, 0, true)
    assert.deepEqual(
      items.map(i => i.label),
      difficulty === 0 ? ['rw', 'locked', 'earned'] : ['rw', 'earned'],
    )
    assert.equal(items[0].insertText, 'rw [$1] at $2')
    assert.equal(completions(current, text, 0, false)[0].insertText, 'rw')
  }
})

test('local suggestions and Unicode hover require a matching preceding step', async () => {
  assert.equal(completions(checked, text, 1, true)[0].label, 'α')
  assert.equal(
    (await hover({}, checked, text, 1, 6)).contents.value,
    'α : True',
  )
  assert.equal(await hover({}, checked, 'intro β\nexact α', 1, 6), null)
})

test('question comments stay out of proof steps without shifting UTF-16 positions', () => {
  const header = question(
    { world: 'World', level: 1 },
    {
      title: 'Equality\r\n-- title',
      descrText: 'Prove it.\nexact secret',
      descrFormat: 'example : True := by',
      conclusion: 'spoiler',
    },
  )
  assert.ok(
    header
      .trim()
      .split('\n')
      .every(line => line.startsWith('--')),
  )
  assert.doesNotMatch(header, /spoiler/)
  assert.deepEqual(parseDocument(header).steps, [])
  const proof = parseDocument(
    (header + '  intro α\n  exact α').replaceAll('\n', '\r\n'),
  )
  assert.deepEqual(proof.steps, ['intro α', 'exact α'])
  assert.deepEqual(proof.sourcePosition(1, 8), {
    line: header.split('\n').length,
    character: 8,
  })
})
