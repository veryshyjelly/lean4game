// Exercise a native worker, including lifetime rules, using the reference proof.
import assert from 'node:assert/strict'
import proof from './fixtures/proof.json' with {type:'json'}
const endpoint = 'http://127.0.0.1:8000/api/lean/'
const post = (path,body) => fetch(endpoint+path, {method:'POST', headers: {'Content-Type':'application/json'},body: JSON.stringify(body)})
const start = async () => {
  const r = await post('start/testgame')
  assert.equal(r.status,201)
  const {id} = await r.json()
  assert.ok(id)
  return (path, data) => post(`instances/${id}/${path}`,data)

}
const {world,level,tactics} = proof
const check = {world,level,tactics,difficulty:2,inventory:[],hovers:true}
const session = await start()
assert.equal((await post('start/testgame')).status,503)
assert.equal((await session('keepalive')).status,204)
assert.equal((await session('check',{...check,level:0})).status,400)
const partial = await (await session('check',{...check,tactics:tactics.slice(0,1),trace:true,hovers:false})).json()
assert.equal(partial.completed,false)
assert.equal(partial.steps[0].goals[0].hints[0].text, proof.hint)
assert.deepEqual(partial.trace.goals[partial.trace.frames[0].before[0]],
  {...partial.steps[0].goals[0], hints:[]})
const full = await (await session('check',check)).json()
assert.equal(full.completed,true)
assert.ok(full.trace == null)
assert.deepEqual(full.steps.flatMap(s=>s.goals.map(g=>g.type)),proof.goals)
assert.deepEqual(await (await session('check',check)).json(),full)
assert.equal((await session('stop')).status,200)
for (const action of ['check','keepalive','stop']) assert.equal((await session(action,check)).status,404)
const pending = await start()
const first = pending('check',check)
assert.equal((await pending('stop')).status,200)
assert.equal((await first).status,404)
console.log('Session cap, diagnostics, warm updates, reuse and retirement passed')
const stats = await (await fetch('http://127.0.0.1:9091/metrics')).text()
assert.match(stats, /^lean4game_checks_active 0$/m)
assert.match(stats, /^lean4game_checks_total\{result="completed"\} 2$/m)
assert.match(stats, /^lean4game_checks_total\{result="incomplete"\} 1$/m)
assert.match(stats, /^lean4game_check_duration_seconds_count [3-4]$/m)

// Strict inventory checks must distinguish term syntax from tactics, even under `by`.
const terms = await start()
const run = async (source, overrides = {}) => {
  const response = await terms('check', {...check, level:2, inventory:['rw','rfl'], tactics:[source], ...overrides})
  assert.equal(response.status, 200)
  return response.json()
}
for (const source of [
  'exact show x + z = y + z from by rw [h]',
  'exact let p := h; by rw [p]',
  'exact have p := h; by rw [p]',
  'exact (suffices p : x + z = y + z from p; by rw [h])',
  'exact match x with | _ => by rw [h]',
  'exact calc\n  x + z = y + z := by rw [h]',
]) {
  const result = await run(source)
  assert.equal(result.completed, true, `${source}: ${JSON.stringify(result.steps)}`)
}
for (const [source, diagnostic, overrides] of [
  ['exact by show x + z = y + z; rw [h]', /tactic 'show' is not available/],
  ['exact by calc x + z = y + z := by rw [h]', /tactic 'calc' is not available/],
  ['exact show _ from by simp [h]', /tactic 'simp' is not available/],
  ['exact show _ from sorry', /uses `sorry`/],
  ['exact show _ from by exact h', /Type mismatch/],
  // `have` is explicitly locked until level 2, even when used in a term.
  ['exact have p := h; by rw [p, g]', /not unlocked the tactic 'have'/, {level:1, inventory:['exact']}],
]) {
  const result = await run(source, overrides)
  assert.equal(result.completed, false, source)
  assert.match(result.steps.flatMap(s => s.diagnostics.map(d => d.message)).join('\n'), diagnostic, source)
}
// An info message from an executed tactic is a snapshot marker, not a timing
// threshold. A suffix edit must reuse it but re-check the changed suffix.
const marker = 'run_tac Lean.logInfo m!"prefix: {← IO.monoNanosNow}"'
const edit = (tail, overrides = {}) => run('', {
  difficulty:0, hovers:false, trace:true, tactics:[marker, tail], ...overrides,
})
const stamp = result => result.steps[1].diagnostics.find(d => d.message.startsWith('prefix: '))?.message
const initial = await edit('rw [h]')
assert.ok(stamp(initial))
assert.equal(initial.completed, true)
const failed = await edit('exact h')
assert.equal(stamp(failed), stamp(initial))
assert.equal(failed.completed, false)
assert.match(failed.steps[2].diagnostics[0].message, /Type mismatch/)
assert.deepEqual(await edit('rw [h]'), initial)
const strict = await edit('rw [h]', {difficulty:2})
assert.notEqual(stamp(strict), stamp(initial))
assert.equal(strict.completed, false)
assert.match(strict.steps[1].diagnostics[0].message, /tactic 'run_tac' is not available/)
const unlocked = await edit('rw [h]', {difficulty:2, inventory:['rw','run_tac','m!']})
assert.notEqual(stamp(unlocked), stamp(strict))
assert.equal(unlocked.completed, true)
// An unfinished trailing `by` is a draft, not a solved outer proof or a
// failed tactic. Comments preserve both the step count and the active state.
const draft = 'have g : x + z = z + y := by\n  rw [h]'
const commented = [draft, '-- next', '/- exact g -/']
const open = await run('', {tactics:commented, trace:true, hovers:false})
assert.equal(open.completed, false)
assert.equal(open.completedWithWarnings, false)
assert.deepEqual(open.steps.flatMap(s => s.diagnostics), [])
assert.equal(open.steps.length, commented.length + 1)
const active = open.steps[1].goals
assert.deepEqual(active.map(g => g.type), ['y + z = z + y'])
assert.ok(!active[0].hyps.some(h => h.names.includes('g')))
for (const s of open.steps.slice(2)) assert.deepEqual(s.goals, active)
const rewrite = open.trace.frames.find(f => f.start[0] === 1)
assert.deepEqual(rewrite.after.map(i => open.trace.goals[i]), active)
const nestedDraft = await run('have p : x = y := by\n  have q : y = x := by')
assert.deepEqual(nestedDraft.steps.flatMap(s => s.diagnostics), [])
assert.equal(nestedDraft.steps.at(-1).goals[0].type, 'y = x')
assert.ok(nestedDraft.steps.at(-1).goals[0].typeWithHover)
// Even when Lean's recovery closes the outer goal, no completion is awarded.
const unfinished = await run('exact by')
assert.equal(unfinished.completedWithWarnings, false)
assert.deepEqual(unfinished.steps.flatMap(s => s.diagnostics), [])
assert.equal(unfinished.steps.at(-1).goals[0].type, 'x + z = y + z')
const split = await run('have p : x = y ∧ y = x := by\n  constructor', {difficulty:0})
assert.deepEqual(split.steps.at(-1).goals.map(g => g.type), ['x = y', 'y = x'])
// A bullet focuses just one case. Lean may admit the case to recover and
// continue with its sibling, but neither the draft nor replay should do so.
const branch = (...tactics) => run('', {difficulty:0, trace:true, hovers:false, tactics})
const induction = 'induction z'
const firstCase = await branch(induction, '·', '-- next')
assert.equal(firstCase.completedWithWarnings, false)
assert.deepEqual(firstCase.steps.flatMap(s => s.diagnostics), [])
const [zero, succ] = firstCase.steps[1].goals
assert.ok(zero && succ)
for (const step of firstCase.steps.slice(2)) assert.deepEqual(step.goals, [zero])
const focused = (result, line) => {
  const frames = result.trace.frames.filter(f => f.start[0] === line && f.start[1] === 2)
  assert.equal(frames.length, 1)
  const [frame] = frames
  assert.deepEqual(frame.before, frame.after)
  return frame.before.map(i => result.trace.goals[i])
}
assert.deepEqual(focused(firstCase, 1), [{...zero, hints:[]}])
const ascii = await branch(induction, '.')
assert.deepEqual(ascii.steps.flatMap(s => s.diagnostics), [])
assert.deepEqual(ascii.steps.at(-1).goals, [zero])
assert.deepEqual(focused(ascii, 1), focused(firstCase, 1))
// Comment-only edits reuse a tactic snapshot with different trailing trivia.
for (const tail of [[], ['-- next']]) {
  const draft = await branch(induction, '· skip', ...tail)
  assert.deepEqual(draft.steps.flatMap(s => s.diagnostics), [])
  assert.deepEqual(draft.steps.at(-1).goals, [zero])
}
const secondCase = await branch(induction, '· rw [h]', '·')
assert.equal(secondCase.completedWithWarnings, false)
assert.deepEqual(secondCase.steps.flatMap(s => s.diagnostics), [])
assert.deepEqual(secondCase.steps.at(-1).goals, [succ])
assert.deepEqual(focused(secondCase, 1), [{...zero, hints:[]}])
assert.deepEqual(focused(secondCase, 2), [{...succ, hints:[]}])
assert.equal((await branch(induction, '· rw [h]', '· rw [h]')).completed, true)
const nestedCase = await branch(induction, '· induction x\n  ·')
assert.deepEqual(nestedCase.steps.flatMap(s => s.diagnostics), [])
assert.deepEqual(nestedCase.steps.at(-1).goals.map(g => g.userName), ['zero.zero'])
const pair = 'have p : x = y ∧ y = x := by\n  constructor\n  · '
for (const [source, target] of [
  [pair, 'x = y'],
  [pair + 'symm', 'y = x'],
  [pair + 'have q : y = x := by', 'y = x'],
  [pair + 'have q : y = x := by exact h.symm', 'x = y'],
]) {
  const result = await run(source, {difficulty:0})
  assert.equal(result.completedWithWarnings, false)
  assert.deepEqual(result.steps.flatMap(s => s.diagnostics), [])
  const current = result.steps.at(-1).goals
  assert.deepEqual(current.map(g => g.type), [target])
  assert.ok(current[0].typeWithHover)
}
// Leaving the block, closing it explicitly, and genuine tactic errors still fail.
for (const [tactics, line, message] of [
  [[induction, '· skip', '· rw [h]'], 1, /unsolved goals/],
  [[induction, '· done'], 1, /unsolved goals/],
  [[induction, '· exact h.symm'], 1, /Type mismatch/],
  [[draft, 'rw [h]'], 0, /unsolved goals/],
  [[draft+'\n  done'], 2, /unsolved goals/],
  [['exact (by skip)'], 0, /unsolved goals/],
  [[draft+'\n  exact h'], 2, /Type mismatch/],
]) {
  const result = await run('', {tactics, difficulty:0})
  assert.equal(result.completedWithWarnings, false)
  const [diag] = result.steps.flatMap(s => s.diagnostics)
  assert.ok(diag, tactics.join('\n'))
  assert.equal(diag.line, line)
  assert.equal(diag.severity, 1)
  assert.match(diag.message, message)
}
// Lean's own term info distinguishes projections, methods, and namespace
// prefixes, including a second dot on the result of the first projection.
const nestedPair = 'have p : (x = y ∧ x = y) ∧ x = y := ⟨⟨h,h⟩,h⟩'
const dots = async expr => {
  const tactics = [nestedPair, 'exact ' + expr]
  const opts = {difficulty:0, hovers:false, tactics}
  const result = await run('', {...opts, trace:true})
  assert.deepEqual(result.steps, (await run('', opts)).steps)
  return result.trace.dots
}
const both = ['And.left', 'And.right']
for (const suffix of ['', 'ri']) {
  const sites = await dots('p.left.' + suffix)
  assert.deepEqual(sites, [
    {start:[1,10],receiver:null,members:both},
    {start:[1,15],receiver:'And.left',members:both},
  ])
}
assert.ok((await dots('p.left.right.')).at(-1).members.includes('Eq.symm'))
const [application] = await dots('(Nat.add_comm x z).sy')
assert.equal(application.receiver, 'Nat.add_comm')
assert.ok(application.members.includes('Eq.symm'))
assert.deepEqual(await dots('Nat.add_comm.'), [])
assert.deepEqual((await dots('(h, h).'))[0].members, ['Prod.fst', 'Prod.snd'])
assert.ok((await dots('(Iff.rfl (a := True)).'))[0].members.includes('Iff.mpr'))
assert.ok((await dots('x.'))[0].members.includes('Nat.add_comm'))
// Inspect a nested proof in unrestricted mode. Verify the checked result
// remains identical and that expansion nodes (e.g. inside rw) stay hidden.
const tacticsWithCases = [
  'have pair : x = y ∧ x = y := by\n  constructor\n  · exact h\n  · have p : y = x := by\n      exact h.symm\n    exact p.symm',
  'rw [h]',
]
const cases = {difficulty:0,tactics:tacticsWithCases}
const plain = await run('', cases)
const traced = await run('', {...cases,trace:true})
assert.equal(traced.completed,true)
assert.deepEqual(traced.steps,plain.steps)
const {frames,goals} = traced.trace
const at = (line,col) => frames.find(f => f.start[0] === line && f.start[1] === col)
assert.equal(at(1,4).after.length,2)
assert.equal(goals[at(4,8).before[0]].type,'y = x')
assert.deepEqual(at(4,8).after,[])
assert.ok(goals[at(5,6).before[0]].hyps.some(h => h.names.includes('p')))
assert.equal(frames.filter(f => f.start[0] === 6).length,1)
assert.ok(goals.every(g => !g.hints.length))
// Introduce hx while the witness is still unknown, then fill the witness.
// The surviving goal and its local context have the same IDs, but both the
// goal and hx must reflect the assignment without changing the earlier frame.
const withWitness = value => run(`have p : ∃ n : Nat, n = x → x = n := by
  refine ⟨?_, ?_⟩
  rotate_left
  intro hx
  rotate_left
  exact ${value}
  exact hx.symm`, {difficulty:0, trace:true, hovers:false})
const witness = await withWitness('x')
const assign = witness.trace.frames.find(f => f.start[0] === 5)
const before = witness.trace.goals[assign.before[1]]
const after = witness.trace.goals[assign.after[0]]
assert.match(before.type, /^x = \?.+$/)
assert.match(before.hyps.at(-1).type, /^\?.+ = x$/)
assert.deepEqual(after.hyps.at(-1).names, ['hx'])
assert.equal(after.hyps.at(-1).type, 'x = x')
assert.equal(after.type, 'x = x')
// Reuse the prefix across revisions but not the assignment in the edited suffix.
const changed = await withWitness('y')
const reassigned = changed.trace.frames.find(f => f.start[0] === 5)
const updated = changed.trace.goals[reassigned.after[0]]
assert.equal(updated.hyps.at(-1).type, 'y = x')
assert.equal(updated.type, 'x = y')
assert.deepEqual(await withWitness('x'), witness)
// Shadowing changes the displayed name and must not overwrite a prior value.
const shadow = await run('', {difficulty:0, hovers:false, tactics:['let n := x', 'let n := y', 'rw [h]']})
assert.equal(shadow.completed, true)
const lets = shadow.steps[2].goals[0].hyps.slice(-2)
assert.deepEqual(lets.map(h => h.value), ['x', 'y'])
assert.notDeepEqual(lets[0].names, lets[1].names)
assert.deepEqual(lets[1].names, ['n'])
// Two swaps restore the initial rendering under a different metavariable ID.
const swaps = await run('rw [Nat.add_comm]\nrw [Nat.add_comm]', {difficulty:0, trace:true, hovers:false})
assert.equal(swaps.trace.goals.length, 2)
assert.deepEqual(swaps.trace.frames[0].before, swaps.trace.frames[1].after)
// Reusing one rendering cannot bypass the frame limit or change the verdict.
const oversized = await run('skip\n'.repeat(512) + 'rw [h]', {difficulty:0, trace:true, hovers:false})
assert.equal(oversized.completed, true)
assert.ok(oversized.trace == null)
assert.equal(oversized.steps.at(-1).goals.length, 0)
// Reusing a compiled hint must still substitute the current player's names.
for (const hovers of [false, true]) {
  const renamed = await run('', {level:1, difficulty:0, hovers,
    tactics:['have player := h', 'clear h', 'rw [player]', 'skip', 'rw [g]']})
  assert.equal(renamed.completed, true)
  const hints = i => renamed.steps[i].goals[0].hints
  assert.equal(hints(0)[0].text, proof.hint)
  assert.equal(hints(2)[0].text, proof.hint.replace('`h`', '`player`'))
  assert.equal(hints(2)[0].rawText, hints(0)[0].rawText)
  assert.equal(new Map(hints(2)[0].varNames).get('h'), 'player')
  assert.deepEqual(hints(3).map(h => h.hidden), [false, true, true])
  assert.deepEqual(hints(4), hints(3))
}
assert.equal((await terms('stop')).status, 200)
console.log('Lean proof terms, nested diagnostics and strict tactic restrictions passed')
