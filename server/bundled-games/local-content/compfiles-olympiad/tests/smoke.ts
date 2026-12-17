import assert from 'node:assert/strict'
import { readFile } from 'node:fs/promises'
import { fileURLToPath } from 'node:url'

import type { ApiProofCheckResult } from '../../../../src/api.js'
import {
  startInstance,
  stopInstance,
} from '../../../../src/lean/leanInstances.js'
import { checkProof } from '../../../../src/lean/proofCheck.js'
import { challengeBatches, proofs } from './proof-fixtures.mjs'

const game = { owner: 'local-content', repo: 'compfiles-olympiad' }
const gamePath = fileURLToPath(new URL('..', import.meta.url))
type CheckLevel = (
  level: number,
  tactics: string[],
  difficulty?: number,
) => Promise<ApiProofCheckResult>

function assertFirstHint(
  result: ApiProofCheckResult,
  step: number,
  expected: RegExp,
  goal = 0,
) {
  // The client displays hints from the first goal and reveals hidden hints in response order.
  const hints = result.steps[step]?.goals[goal]?.hints ?? []
  assert.ok(hints.length > 0, `No hints at step ${step}`)
  assert.ok(
    hints.every(hint => hint.hidden),
    `Unexpected visible hint at step ${step}`,
  )
  assert.match(
    hints[0].text,
    expected,
    `Wrong first hint at step ${step}: ${hints[0].text}`,
  )
}

function assertIncomplete(result: ApiProofCheckResult) {
  assert.equal(result.completed, false)
  assert.equal(result.completedWithWarnings, false)
}

function assertRejected(result: ApiProofCheckResult, diagnostic: RegExp) {
  assertIncomplete(result)
  const errors = result.steps
    .flatMap(step => step.diagnostics)
    .filter(({ severity }) => severity === 1)
    .map(({ message }) => message)
  assert.match(errors.join('\n'), diagnostic)
}

async function checkInequalities(check: CheckLevel) {
  const { warmup: warmupTactics, challenge: proof } = proofs.Inequalities
  const warmup = await check(1, warmupTactics)
  assert.ok(warmup.completed, JSON.stringify(warmup.steps.at(-1)?.diagnostics))
  assertFirstHint(warmup, 0, /Try `ring`/)
  assertRejected(await check(1, ['exact ha']), /unknown identifier.*ha/i)

  const challenge = await check(
    2,
    proof.map(([tactic]) => tactic),
  )
  assert.ok(
    challenge.completed,
    JSON.stringify(challenge.steps.flatMap(step => step.diagnostics)),
  )
  proof.forEach(([, hint], step) => assertFirstHint(challenge, step, hint))

  const partial = await check(
    2,
    proof.slice(0, 2).map(([tactic]) => tactic),
  )
  assertIncomplete(partial)
  assert.equal(partial.steps.at(-1)?.goals.length, 2)
  assertFirstHint(partial, 2, /Apply `swap` to the order `a, c, b`.*`flipped`/)
  assertRejected(await check(2, ['exact ha']), /type mismatch/i)

  for (const name of ['Imo1964P2.imo1964_p2', 'Imo1964P2.schur']) {
    // Test name resolution, not merely whether strict inventory blocks the declaration.
    const result = await check(2, [`exact ${name}`], 0)
    assertRejected(
      result,
      new RegExp(
        `unknown (?:identifier|constant).*${name.replace('.', '\\.')}`,
        'i',
      ),
    )
  }
}

async function checkNumberTheory(check: CheckLevel) {
  const { warmup: warmupTactics, challenge: proof } = proofs.NumberTheory
  const warmup = await check(1, warmupTactics)
  assert.ok(warmup.completed, JSON.stringify(warmup.steps.at(-1)?.diagnostics))
  assertFirstHint(warmup, 0, /Supply the quotient with `use b \^ 2/)
  assertFirstHint(warmup, 1, /Try `linear_combination b \* d \* h`/)
  assertIncomplete(await check(1, warmupTactics.slice(0, 1)))
  assertRejected(await check(1, ['linear_combination h']), /not a comparison/i)

  const tactics = proof.map(([tactic]) => tactic)
  const challenge = await check(2, tactics)
  assert.ok(
    challenge.completed,
    JSON.stringify(challenge.steps.flatMap(step => step.diagnostics)),
  )
  proof.forEach(([, hint], step) => assertFirstHint(challenge, step, hint))

  const partial = await check(2, tactics.slice(0, 6))
  assertIncomplete(partial)
  assert.equal(partial.steps.at(-1)?.goals.length, 2)
  assertFirstHint(partial, 6, proof[6][1])
  assertFirstHint(partial, 6, proof[9][1], 1)
  assertRejected(await check(2, ['exact h']), /type mismatch/i)
  for (const name of ['Imo2001P6.imo2001_p6', 'imo2001_q6']) {
    assertRejected(
      await check(2, [`exact ${name}`], 0),
      new RegExp(
        `unknown (?:identifier|constant).*${name.replace('.', '\\.')}`,
        'i',
      ),
    )
  }
}

async function checkTheoremInventory(
  world: string,
  level: number,
  check: CheckLevel,
) {
  const { theorems } = JSON.parse(
    await readFile(
      new URL(`../.lake/gamedata/level__${world}__${level}.json`, import.meta.url),
      'utf8',
    ),
  ) as {
    theorems: { name: string; locked: boolean; disabled: boolean; hidden: boolean }[]
  }
  const names = theorems
    .filter(({ locked, disabled, hidden }) => !locked && !disabled && !hidden)
    .map(({ name }) => name)
  if (world === 'NumberTheory') {
    assert.ok(names.includes('olympiad_gap'), 'Missing carried-over factorization')
    assert.ok(!names.includes('olympiad1964_triangle_bound'))
  }
  if (names.length === 0) return
  const result = await check(level, names.map(name => `have := @${name}`))
  assertIncomplete(result)
  assert.deepEqual(
    result.steps.slice(1).flatMap(step => step.diagnostics),
    [],
    `${world} ${level}: could not use selectable theorem inventory`,
  )
}

async function checkPilotInventory() {
  const inequalityTheorems = 'add_nonneg le_of_not_ge le_total le_trans mul_nonneg olympiad_gap sq_nonneg sub_nonneg'
  const baseline = {
    'Inequalities/1': ['+ring', ''],
    'Inequalities/2': ['+apply +exact +have +linarith +rcases ring +rw +wlog',
      inequalityTheorems.replace(/\S+/g, '+$&')],
    'NumberTheory/1': ['apply exact have linarith +linear_combination rcases ring rw +use wlog',
      inequalityTheorems],
    'NumberTheory/2': ['apply exact have +intro linarith linear_combination +nlinarith +omega +positivity rcases ring rw use wlog',
      '+Int.le_of_dvd +Prime.left_dvd_or_dvd_right_of_dvd_mul add_nonneg le_of_not_ge le_total le_trans mul_nonneg +olympiad2001_dvd_product olympiad_gap sq_nonneg sub_nonneg'],
  }
  for (const [address, [tactics, theorems]] of Object.entries(baseline)) {
    const level = JSON.parse(await readFile(
      new URL(`../.lake/gamedata/level__${address.replace('/', '__')}.json`, import.meta.url), 'utf8',
    ))
    type Tile = { name: string; locked: boolean; disabled: boolean; hidden: boolean; new: boolean }
    for (const [kind, expected] of Object.entries({ tactics, theorems, definitions: '' })) {
      const available = (level[kind] as Tile[])
        .filter(tile => !tile.locked && !tile.disabled && !tile.hidden)
        .map(tile => `${tile.new ? '+' : ''}${tile.name}`)
      assert.deepEqual(available, expected ? expected.split(' ') : [], `${address}: changed ${kind} unlocks`)
    }
  }
}

async function checkProgression() {
  await checkPilotInventory()
  const { worlds } = JSON.parse(
    await readFile(
      new URL('../.lake/gamedata/game.json', import.meta.url),
      'utf8',
    ),
  )
  assert.deepEqual(worlds.edges, [['Inequalities', 'NumberTheory']])
  assert.deepEqual(
    Object.fromEntries(
      Object.entries(worlds.nodes).map(([name, world]) => [
        name,
        (world as { levels: { title: string }[] }).levels.map(
          ({ title }) => title,
        ),
      ]),
    ),
    {
      Inequalities: ['Factor the gap', 'IMO 1964, Problem 2'],
      NumberTheory: ['Find the quotient', 'IMO 2001, Problem 6'],
      ...Object.fromEntries(Object.entries(challengeBatches).map(([world, fixtures]) =>
        [world, fixtures.map(({ title }) => title)])),
    },
  )
}

async function checkHintTranslations() {
  const pot = await readFile(
    new URL('../.i18n/en/Game.pot', import.meta.url),
    'utf8',
  )
  for (const hint of [
    'Try §0: both sides are polynomials, so you do not need to expand them by hand.',
    'Start with §0. In the case where §1 fails, swap the roles of §2 and §3.',
    'Supply the quotient with §0.',
    'Subtracting the divisor times the quotient from the dividend gives §0 times the difference in §1. Try §2.',
    'Split the prime-divisor alternatives with §0.',
    'The bound goes the wrong way: the difference is §0. Try §1.',
  ]) {
    assert.ok(pot.includes(`msgid "${hint}"`), `Missing POT hint: ${hint}`)
  }
}

async function checkBatch(world: keyof typeof challengeBatches, check: CheckLevel) {
  const fixtures = challengeBatches[world]
  const started = performance.now()
  const failures: Error[] = []
  for (const fixture of fixtures) {
    const { level, hint, tactics, upstream } = fixture
    const label = `${world}/${level} (${upstream})`
    const start = performance.now()
    try {
      const result = await check(level, tactics)
      assert.ok(result.completed, JSON.stringify(result.steps.flatMap(step => step.diagnostics)))
      assertFirstHint(result, 0, hint)
      assertIncomplete(await check(level, tactics.slice(0, -1)))
      assertRejected(await check(level, ['exact True.intro']), /type mismatch/i)
      if ('wrongWitness' in fixture && fixture.wrongWitness) {
        const { tactics: wrongTactics, goal } = fixture.wrongWitness
        const wrong = await check(level, wrongTactics)
        const witness = wrong.steps[1]
        assert.equal(witness?.tactic, wrongTactics[0])
        assert.equal(witness.diagnostics.some(({ severity }) => severity === 1), false)
        assert.equal(witness.goals.length, 1)
        assert.match(witness.goals[0].type, goal)
        assertIncomplete(wrong)
      }
      const unavailable = new RegExp(`unknown (?:identifier|constant).*${upstream.replace('.', '\\.')}`, 'i')
      assertRejected(await check(level, [`exact ${upstream}`], 0), unavailable)
      console.log(`${label}: passed (${Math.round(performance.now() - start)}ms)`)
    } catch (cause) {
      failures.push(new Error(`${label} failed`, { cause }))
    }
  }
  console.log(`${world}: ${fixtures.length - failures.length}/${fixtures.length} passed (${Math.round(performance.now() - started)}ms)`)
  if (failures.length) throw new AggregateError(failures, `${world} smoke checks failed`)
}

async function main() {
  const [batch, ...extra] = process.argv.slice(2)
  assert.ok(extra.length === 0 && (!batch || Object.hasOwn(challengeBatches, batch)),
    `Specify one of: ${Object.keys(challengeBatches).join(', ')}`)
  await checkProgression()
  await checkHintTranslations()
  const instance = startInstance(gamePath, game)
  const checkWorld =
    (world: string): CheckLevel =>
    (level, tactics, difficulty = 2) =>
      checkProof({ instance, world, level, tactics, difficulty, inventory: [] })
  try {
    if (batch) {
      await checkBatch(batch as keyof typeof challengeBatches, checkWorld(batch))
      return
    }
    for (const world of ['Inequalities', 'NumberTheory']) {
      for (const level of [1, 2]) {
        const shortcut = await checkWorld(world)(level, ['exact?'], 0)
        assert.ok(
          !shortcut.completed && !shortcut.completedWithWarnings,
          `${world} ${level}: exact? closed the goal: ${JSON.stringify(shortcut.steps)}`,
        )
        assertRejected(shortcut, /`exact\?` could not close the goal/i)
        await checkTheoremInventory(world, level, checkWorld(world))
      }
    }
    await checkInequalities(checkWorld('Inequalities'))
    await checkNumberTheory(checkWorld('NumberTheory'))
    for (const world of Object.keys(challengeBatches) as (keyof typeof challengeBatches)[]) {
      await checkBatch(world, checkWorld(world))
    }
    console.log('Compfiles Olympiad: all worlds passed smoke checks')
  } finally {
    stopInstance(instance.id)
  }
}

main().catch((error: unknown) => {
  console.error(error)
  process.exitCode = 1
})
