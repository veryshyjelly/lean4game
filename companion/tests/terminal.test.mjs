import assert from 'node:assert/strict'
import test from 'node:test'

import { parseDocument } from '../src/question.ts'
import { render } from '../src/terminal.ts'

const path = 'Basics/01.leangame'
const checked = {
  file: { path, world: 'Basics', level: 1 },
  proof: parseDocument('-- Level 1\n\n  bad'),
  progress: { data: {} },
  data: { title: 'Equality', conclusion: 'Well done!' },
  result: {
    steps: [
      {
        diagnostics: [],
        goals: [
          {
            hyps: [{ names: ['h'], type: 'x = y' }],
            type: 'y = x',
            hints: [{ text: 'Try symmetry' }, { hidden: true, text: 'secret' }],
          },
        ],
      },
      {
        goals: [],
        diagnostics: [
          {
            severity: 1,
            line: 0,
            character: 2,
            message: 'Unknown tactic\x1b[2J',
          },
        ],
      },
    ],
  },
}

test('failed tactic keeps the previous goal and maps the diagnostic past the question', () => {
  const body = render('a/b', { path, checked }, { columns: 32 })
  assert.match(body, /Error · 3:3/)
  assert.match(body, /Goal\n  h : x = y\n⊢ y = x/)
  assert.match(body, /Hint: Try symmetry\nhint · 1 more available/)
  assert.doesNotMatch(body, /secret|\x1b/)
  assert.ok(body.split('\n').every(line => line.length <= 32))
})

test('only saved current completions show the conclusion and next level', () => {
  const solved = { ...checked, result: { steps: [], completed: true } }
  const options = { next: 'Basics/02.leangame' }
  const show = (unsaved, checking) =>
    render(
      'a/b',
      { path, checked: { ...solved, unsaved } },
      { ...options, checking },
    )
  assert.match(
    show(false, false),
    /✓ Completed\n\nWell done!\n\nnext → Basics\/02/,
  )
  assert.match(show(true, false), /save to finish/)
  assert.match(show(false, true), /previous result/)
  for (const text of [show(true, false), show(false, true)])
    assert.doesNotMatch(text, /Completed|Well done|next →/)
})
