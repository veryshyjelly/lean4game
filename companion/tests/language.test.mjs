import assert from 'node:assert/strict'
import test from 'node:test'

import { parseProof } from '@lean4game/shared/proof'

import { completions, hover, items } from '../src/language.ts'
import { question, parseDocument } from '../src/question.ts'

const text = 'intro α\nexact α'
const checked = {
  proof: parseProof(text),
  data: {
    tactics: [
      { name: 'rw', insert: 'rw [$,] at $_' },
      { name: 'skip', disabled: true },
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

test('only unrestricted mode bypasses locks; never suggest disabled items', () => {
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

const addSucc = { name: 'MyNat.add_succ', displayName: 'add_succ' }
const addition = {
  ...checked,
  data: { ...checked.data, statementName: 'MyNat.succ_add', theorems: [addSucc] },
}

test('prefer a same-namespace theorem alias but keep explicit qualification usable', () => {
  const choices = completions(addition, 'rw [add]', 0, true, 7)
  assert.equal(choices[0].label, 'add_succ')
  assert.equal(choices[0].insertText, 'add_succ')
  assert.equal(choices[0].detail, 'MyNat.add_succ')
  assert.ok(!choices.some(c => c.insertText === 'MyNat.add_succ'))
  const prefix = 'rw [MyNat.ad'
  const explicit = completions(addition, prefix + ']', 0, true, prefix.length)
  assert.deepEqual(explicit.map(c => c.insertText), ['add_succ'])
})

test('do not infer aliases across namespaces, ambiguous names, overrides or local shadows', () => {
  for (const data of [
    { statementName: null },
    { statementName: 'Other.succ_add' },
    { theorems: [addSucc, { name: 'Other.add_succ', displayName: 'add_succ' }] },
    { theorems: [{ ...addSucc, insert: 'MyNat.add_succ' }] },
    { theorems: [{ ...addSucc, displayName: 'Addition' }] },
  ]) {
    const level = { ...addition, data: { ...addition.data, ...data } }
    assert.ok(!completions(level, 'rw [', 0, true).some(c => c.label === 'add_succ'))
  }
  const shadow = { ...addition, data: { ...addition.data,
    theorems: [{ name: 'MyNat.α', displayName: 'α' }],
  } }
  const names = completions(shadow, text, 1, true).filter(c => c.label === 'α')
  assert.deepEqual(names.map(c => c.kind), [6])
})


test('anonymous examples infer only a shared theorem namespace', () => {
  const two = { name: 'MyNat.two_eq_succ_one', displayName: 'two_eq_succ_one' }
  const suggest = theorems => completions({
    ...addition,
    data: { ...addition.data, statementName: '[anonymous]', tactics: [], theorems },
  }, 'rw [two', 0, true).map(c => c.insertText)
  assert.deepEqual(suggest([two, addSucc]), ['two_eq_succ_one', 'add_succ'])
  assert.equal(suggest([two, { name: 'Other.foo', displayName: 'foo' }])[0], two.name)
  assert.equal(suggest([two, { name: 'foo', displayName: 'foo' }])[0], two.name)
})


test('completion includes permitted hidden tactics without revealing inventory spoilers', () => {
  const level = {
    ...checked,
    data: {
      tactics: [
        { name: 'nth_rewrite', hidden: true },
        { name: 'earned', hidden: true, locked: true },
        { name: 'locked', hidden: true, locked: true },
        { name: 'disabled', hidden: true, disabled: true },
      ],
      theorems: [{ name: 'solution', hidden: true }],
      definitions: [{ name: 'secret', hidden: true }],
    },
  }
  assert.deepEqual(items(level), [])
  assert.deepEqual(completions(level, 'nth', 0, true).map(c => c.label), [
    'nth_rewrite', 'earned',
  ])
})
