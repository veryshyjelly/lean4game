import assert from 'node:assert/strict'
import test from 'node:test'

import { dockState, screen } from '../src/dock.ts'
import { mouseInput } from '../src/mouse.ts'
import { render } from '../src/panel.ts'
import { parseDocument } from '../src/question.ts'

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

test('mouse reports survive split reads without leaking coordinates to hotkeys', () => {
  const events = []
  const input = mouseInput(e => events.push(e))
  let typed = ''
  input.keys.on('data', chunk => {
    typed += chunk
  })
  input.feed('2\x1b[')
  input.feed('<0;16;')
  input.feed('2M\x1b[<0;16;2m\x1b[<65;5;4M\x1b[<64;5;4Mq')
  assert.deepEqual(events, [
    { button: 0, x: 16, y: 2 },
    { button: 65, x: 5, y: 4 },
    { button: 64, x: 5, y: 4 },
  ])
  assert.equal(typed, '2q')
  input.close()
})

test('level hit targets follow wrapped rows and scroll offsets', () => {
  const workspace = {
    game: 'a/b',
    files: Array.from({ length: 12 }, (_, i) => ({
      world: 'A long world name here',
      level: i + 1,
      path: `${i}`,
    })),
  }
  const state = { ...dockState(), tab: 3, followSelection: false, scroll: 4 }
  const frame = screen(workspace, { path: '0' }, state, 26, 15, true)
  assert.deepEqual(frame.hit(4, 4), { item: 2 })
  assert.deepEqual(frame.hit(4, 5), { item: 2 })
  assert.deepEqual(frame.hit(4, 6), { item: 3 })
  assert.deepEqual(frame.hit(4, 2), { tab: 1 })
  assert.ok(!frame.hit(24, 14).item)
})
