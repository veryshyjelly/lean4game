import assert from 'node:assert/strict'
import test from 'node:test'

import { dockState, screen } from '../src/dock.ts'
import { markdown } from '../src/markdown.ts'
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

test('switching tabs never moves labels or mouse targets', () => {
  const workspace = { game: 'a/b', files: [checked.file] }
  for (const [columns, labels] of [
    [31, ['1 Chat', '2 Inventory', '3 Map']],
    [25, ['1 Chat', '2 Inv', '3 Map']],
    [12, ['1', '2', '3']],
  ]) {
    for (const color of [true, false]) {
      for (const tab of [1, 2, 3]) {
        const frame = screen(workspace, { path }, { ...dockState(), tab }, columns, 22, color)
        const row = frame.text.split('\r\n')[1].replace(/\x1b\[[\d;]*m/g, '')
        assert.equal(row.replace(/[\[\]]/g, ' '), `  ${labels.join('  ')} `)
        let x = 2
        for (const [i, label] of labels.entries()) {
          for (let n = 0; n < label.length + 2; n++)
            assert.equal(frame.hit(x++, 2).tab, i + 1)
        }
        assert.equal(frame.hit(x, 2).tab, undefined)
      }
    }
  }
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
  workspace.files[1].title = 'A level long enough to wrap'
  const frame = screen(workspace, { path: '0' }, state, 26, 15, true)
  assert.deepEqual(frame.hit(4, 8), { item: 1 })
  assert.deepEqual(frame.hit(4, 9), { item: 1 })
  assert.deepEqual(frame.hit(4, 10), { item: 2 })
  assert.deepEqual(frame.hit(4, 2), { tab: 1 })
  assert.ok(!frame.hit(24, 14).item)
})

test('proof stays pinned across Chat, Inventory, docs and Levels while only the lower panel scrolls', () => {
  const workspace = { game: 'a/b', files: [checked.file] }
  const live = {
    ...checked,
    data: {
      ...checked.data,
      tactics: [{ name: 'rw' }],
      theorems: [],
      definitions: [],
    },
  }
  const headers = []
  for (const mode of [
    { tab: 1 },
    { tab: 2 },
    { tab: 2, detail: 'Rewrite a goal' },
    { tab: 3 },
  ]) {
    const state = { ...dockState(), ...mode, scroll: 5 }
    const frame = screen(
      workspace,
      { path, checked: live },
      state,
      42,
      24,
      false,
    )
    const top = frame.text.split('┄')[0].split('\r\n').slice(3).join('\n')
    assert.match(top, /BASICS \/ 01 · Equality/)
    assert.match(top, /h : x = y/)
    assert.match(top, /⊢ y = x/)
    assert.doesNotMatch(frame.text, /secret/)
    headers.push(top)
  }
  assert.equal(new Set(headers).size, 1)
})

test('grouped inventory includes available statements and only entry rows are clickable', () => {
  const workspace = { game: 'a/b', files: [checked.file] }
  const data = {
    title: 'Equality',
    tactics: [{ name: 'rw' }, { name: 'secret', hidden: true }],
    theorems: [
      {
        name: 'Nat.add_comm',
        displayName: 'add_comm',
        altTitle: '(x y : Nat) : x + y = y + x',
      },
    ],
    definitions: [],
  }
  const state = { ...dockState(), tab: 2 }
  const view = { path, checked: { ...checked, data } }
  const inventory = screen(workspace, view, state, 44, 30, false)
  const rows = inventory.text.split('\r\n')
  const hit = text =>
    inventory.hit(5, rows.findIndex(line => line.includes(text)) + 1).item
  assert.match(
    inventory.text,
    /TACTICS[\s\S]*rw  Rewrite using an equality[\s\S]*THEOREMS[\s\S]*add_comm[\s\S]*x \+ y = y \+ x/,
  )
  assert.doesNotMatch(inventory.text, /secret|DEFINITIONS/)
  assert.equal(hit('TACTICS'), undefined)
  assert.equal(hit('THEOREMS'), undefined)
  assert.equal(hit('add_comm'), 1)
  assert.equal(hit('x + y = y + x'), 1)
  state.tab = 3
  workspace.files[0] = { ...checked.file, title: 'First equality' }
  assert.match(
    screen(workspace, view, state, 44, 30, false).text,
    /BASICS WORLD[\s\S]*› 01 First equality/,
  )
})

test('map draws forks, filters branches and keeps a join locked until both parents are complete', () => {
  const files = ['Basics', 'Left', 'Right', 'Join'].map(world => ({
    world,
    level: 1,
    path: world + '/01.leangame',
    title: world + ' exercise',
  }))
  const workspace = {
    game: 'a/b',
    files,
    edges: [
      ['Basics', 'Left'],
      ['Basics', 'Right'],
    ],
  }
  const state = { ...dockState(), tab: 3 }
  const view = {
    path,
    checked: {
      ...checked,
      progress: { difficulty: 2, data: { Basics: { 1: { completed: true } } } },
    },
  }
  const draw = () => screen(workspace, view, state, 48, 32, false)
  assert.match(draw().text, /├─+┐/)
  workspace.edges.push(['Left', 'Join'], ['Right', 'Join'])
  const frame = draw()
  assert.match(frame.text, /└─+┬─+┘|└─+┐/)
  assert.match(frame.text, /⊢ y = x/)
  assert.doesNotMatch(frame.text, /Left exercise/)
  const lines = frame.text.split('\r\n')
  for (const [i, id] of ['Left', 'Right', 'Join'].entries()) {
    const y = lines.findIndex(line => line.includes(id))
    assert.deepEqual(frame.hit(lines[y].indexOf(id) + 1, y + 1), {
      item: i + 1,
    })
  }
  state.branches = true
  assert.deepEqual(
    draw().choices.map(w => w.id),
    ['Left', 'Right'],
  )
  state.branches = false
  state.world = 'Left'
  assert.match(draw().text, /Left exercise/)
  assert.doesNotMatch(draw().text, /Right exercise/)
})

test('inventory Markdown renders Lean docstrings and wraps bullets without altering statements', () => {
  const detail = {
    name: 'have',
    statement: 'x * y * z',
    content:
      '*(lean docstring)*\\\nThe `have` tactic.\n\n## Properties and relations\n\n* `have h : t := e` adds a hypothesis to the local context.\n* **Next**\n\n```lean\n  exact h\n```',
  }
  const draw = color =>
    screen(
      { game: 'a/b', files: [checked.file] },
      { path, checked },
      { ...dockState(), tab: 2, detail },
      42,
      40,
      color,
    ).text
  const text = draw(false)
  assert.match(text, /x \* y \* z/)
  assert.doesNotMatch(text, /lean docstring/)
  assert.match(text, /The have tactic/)
  assert.match(
    text,
    /• have h : t := e adds a hypothesis to\s+the local context/,
  )
  assert.doesNotMatch(text, /##|`|\*\*|\\|\x1b/)
  assert.match(draw(true), /\x1b\[95mhave h : t := e/)
})

test('guide renders Markdown without accepting encoded terminal escapes', () => {
  const data = {
    ...checked.data,
    introduction: '**Try** `rw` on $x = y$ with `$x$` &#27;[2J',
  }
  const text = render('a/b', { path, checked: { ...checked, data } })
  assert.match(text, /Try rw on x = y with \$x\$/)
  assert.doesNotMatch(text, /\x1b|\*\*|`/)
})

test('guide continuations align with the left margin after an exact-width row', () => {
  const data = {
    ...checked.data,
    introduction: 'On the way to `add_comm` this is proof that `b = 0` works.',
  }
  const width = 'On the way to add_comm this is proof'.length
  for (const color of [true, false]) {
    const frame = screen(
      { game: 'a/b', files: [checked.file] },
      { path, checked: { ...checked, data } },
      dockState(), width + 3, 40, color,
    )
    const rows = frame.text.replace(/\x1b\[[\d;]*m/g, '').split('\r\n')
    const start = rows.indexOf(' LEVEL GUIDE') + 2
    assert.deepEqual(rows.slice(start, start + 2), [
      ' On the way to add_comm this is proof',
      ' that b = 0 works.',
    ])
  }
})

test('inventory shortens local names in summaries and details, not lookup keys', () => {
  const workspace = { game: 'a/b', files: [checked.file] }
  const tile = {
    name: 'MyNat.add_succ', displayName: 'add_succ',
    altTitle: '(a d : ℕ) : a + MyNat.succ d = MyNat.succ (a + d)',
  }
  const data = { statementName: '[anonymous]', tactics: [], theorems: [tile], definitions: [] }
  const draw = detail => screen(workspace, { path, checked: { ...checked, data } },
    { ...dockState(), tab: 2, detail }, 76, 32, false)
  const list = draw('')
  assert.equal(list.entries[0].tile.name, 'MyNat.add_succ')
  assert.ok(list.text.includes('a + succ d = succ (a + d)'))
  const detail = statement => draw({ name: 'add_succ', statement }).text
  assert.ok(detail(tile.altTitle).includes('a + succ d = succ (a + d)'))
  for (const line of ['MyNat.succ n = Nat.succ n', 'Other.MyNat.succ MyNat.Inner.x', '"MyNat.succ"'])
    assert.ok(detail(line).includes(line))
})

test('Chat shows initial, branching and solved states without replaying hidden hints', () => {
  const goal = (type, userName, hyps = []) => ({
    type, userName, hyps, hints: [{ hidden: true, text: 'secret' }],
  })
  const steps = [
    { tactic: '', goals: [goal('P n')], diagnostics: [] },
    { tactic: 'induction n', diagnostics: [], goals: [
      goal('P 0', 'zero'),
      goal('P (succ k)', 'succ', [{ names: ['ih'], type: 'P k' }]),
    ] },
    { tactic: 'exact base', goals: [goal('P (succ k)')], diagnostics: [] },
    { tactic: 'exact step k ih', goals: [], diagnostics: [] },
  ]
  const data = { ...checked.data, tactics: [], theorems: [], definitions: [] }
  const draw = (tab, rows = 45, scroll = 0) => screen(
    { game: 'a/b', files: [checked.file] },
    { path, checked: { ...checked, data, result: { steps, completed: true } } },
    { ...dockState(), tab, scroll }, 50, rows, false,
  ).text
  const chat = draw(1)
  assert.match(chat, /PROOF STEPS\s+Initial goal\s+⊢ P n\s+1\. induction n/)
  assert.match(chat, /case zero\s+⊢ P 0\s+case succ\s+ih : P k\s+⊢ P \(succ k\)/)
  assert.match(chat, /2\. exact base\s+⊢ P \(succ k\)\s+3\. exact step k ih\s+No goals remaining/)
  assert.doesNotMatch(chat, /secret/)
  assert.match(draw(1, 17, Infinity), /No goals remaining/)
  assert.doesNotMatch(draw(2), /PROOF STEPS/)
})

test('a failed step never appears solved and never injects terminal escapes', () => {
  const steps = [checked.result.steps[0], { ...checked.result.steps[1], tactic: 'bad\x1b[2J' }]
  const output = render('a/b', { path, checked: { ...checked, result: { steps } } }, { compact: true })
  assert.match(output, /1\. bad\[2J\s+✗ Error/)
  assert.doesNotMatch(output, /No goals remaining|secret|\x1b/)
})


test('guide math renders TeX operators without changing code or unknown commands', () => {
  const guide = 'You can prove $1\\times m=m$ in at least three ways.'
  assert.equal(markdown(guide, 80), 'You can prove 1 × m = m in at least three ways.')
  assert.ok(markdown(guide, 80, true).includes('\x1b[33m1 × m = m\x1b[0m'))
  assert.equal(markdown('$\\operatorname{succ} a \\leq b$', 80), 'succ a ≤ b')
  assert.equal(markdown('`$1\\times m=m$` and $\\timescale$', 80), '$1\\times m=m$ and \\timescale')
  assert.equal(markdown('```lean\n-- $1\\times m=m$\n```', 80), '  -- $1\\times m=m$')
})


test('math uses Lean symbols for number sets, Greek letters and quantifiers only in prose', () => {
  const guide = String.raw`$\forall n \in \mathbb{N}, \exists m \in \N, n \dvd m$`
  assert.equal(markdown(guide, 80), '∀ n ∈ ℕ, ∃ m ∈ ℕ, n ∣ m')
  assert.equal(markdown(String.raw`$\alpha \to \beta$`, 80), 'α → β')
  assert.equal(markdown(String.raw`$\frac{a}{b}$`, 80), String.raw`\frac{a}{b}`)
  assert.equal(markdown('`\\forall` and \\alpha', 80), '\\forall and \\alpha')
})

test('unlocked rewards use short names unless ambiguous and retain their IDs', () => {
  const theorem = { name: 'MyNat.one_mul', displayName: 'one_mul', new: true }
  const data = {
    statementName: theorem.name, tactics: [], theorems: [theorem], definitions: [],
  }
  const draw = () => screen(
    { game: 'a/b', files: [checked.file] },
    { path, checked: { ...checked, data, result: { completed: true, steps: [] } } },
    dockState(), 60, 24, false,
  ).text
  assert.match(draw(), /UNLOCKED\s+one_mul\r\n/)
  assert.equal(theorem.name, 'MyNat.one_mul')
  data.theorems.push({ ...theorem, name: 'Other.one_mul' })
  assert.match(draw(), /UNLOCKED\s+MyNat\.one_mul · Other\.one_mul/)
})

test('Implication guide renders the arrow and removes Markdown from the title', () => {
  const data = {
    ...checked.data,
    title: 'The `exact` tactic',
    introduction: 'Prove theorems of the form $P\\implies Q$.',
  }
  const output = render('a/b', { path, checked: { ...checked, data } }, { compact: true })
  assert.match(output, /The exact tactic/)
  assert.match(output, /Prove theorems of the form P ⇒ Q\./)
  assert.doesNotMatch(output, /`|\\implies/)
})
