import assert from 'node:assert/strict'
import { games as entries, ids } from './manifest.mjs'
import { execFileSync, spawn } from 'node:child_process'
import { existsSync, readdirSync, readFileSync } from 'node:fs'
import { mkdir, mkdtemp, rm, writeFile } from 'node:fs/promises'
import { setTimeout as delay } from 'node:timers/promises'

assert.notEqual(process.env.NO_BWRAP, 'true')
assert.equal(process.env.LEAN4GAME_OFFLINE_TOOLCHAIN, 'true')
// A stale installation must neither duplicate nor override the bundled game.
const games = await mkdtemp('/tmp/lean4game-catalog-')
const collision = `${games}/nng4/.lake/gamedata`
await mkdir(collision, { recursive: true })
await writeFile(`${collision}/game.json`, '{}')
const server = spawn('lean4game-server', [], {
  stdio: 'inherit', env: { ...process.env, GAMES_DIR: games, LEAN4GAME_METRICS: 'true' },
})
const base = `http://127.0.0.1:${process.env.PORT ?? 8000}`

// Let the server return its own 504 before the test client gives up.
const proofTimeout = (Number(process.env.LEAN_CHECK_TIMEOUT_MS) || 120_000) + 10_000

async function request(path, body) {
  const proof = path.endsWith('/check')
  const label = proof ? `proof ${body.world}/${body.level}` : path
  const started = performance.now()
  const elapsed = () => `${Math.round(performance.now() - started)}ms`
  if (proof) console.log(`${label}: starting (${body.tactics.length} tactics)`)
  try {
    const response = await fetch(base + path, {
      method: body === undefined ? 'GET' : 'POST',
      ...(body === undefined ? {} : {
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(body),
      }),
      signal: AbortSignal.timeout(proof ? proofTimeout : 60_000),
    })
    if (!response.ok) throw new Error(`HTTP ${response.status}: ${await response.text()}`)
    const result = response.status === 204 ? undefined : await response.json()
    if (proof) console.log(`${label}: responded in ${elapsed()}`)
    return result
  } catch (cause) {
    throw new Error(`${label} failed after ${elapsed()}: ${cause.message}`, { cause })
  }
}

// Each lane owns its own Lean instance; never queue concurrent checks on one LSP.
// Wait for both lanes to finish cleanup even when one of the proofs fails.
async function inPairs(items, run) {
  for (let i = 0; i < items.length; i += 2) {
    const results = await Promise.allSettled(items.slice(i, i + 2).map(run))
    for (const result of results) if (result.status === 'rejected') throw result.reason
  }
}

function verifySharedLibraries() {
  const wrapper = '/app/server/scripts/bubblewrap.sh'
  for (const { id, dependencies } of entries) {
    const dir = `/app/server/bundled-games/${id}`
    const packages = readFileSync(`/app/server/bindings/${id}`, 'utf8').trim().split('\n')
    assert(packages.includes('i18n'), id)
    assert.equal(packages.includes('mathlib'), dependencies !== 'engine', id)
    assert.equal(packages.includes('verbose'), dependencies === 'verbose', id)
    assert.equal(packages.includes('cslib'), dependencies === 'cslib', id)
    for (const name of packages) {
      assert.deepEqual(readdirSync(`${dir}/.lake/packages/${name}`), [], `${id}: duplicate ${name}`)
    }
    const mounts = execFileSync(wrapper, [dir, '--', 'cat', '/proc/self/mountinfo'], { encoding: 'utf8' })
      .trim().split('\n').map(line => line.split(' '))
    assert(mounts.some(row => row[4] === '/lean' && row[5].split(',').includes('ro')), id)
    const prefix = '/game/.lake/packages/'
    const mounted = mounts.filter(row => row[4].startsWith(prefix)).map(row => row[4].slice(prefix.length))
    assert.deepEqual(mounted.sort(), [...packages].sort(), `${id}: sandbox mounts differ from bindings`)
    for (const name of packages) {
      const mount = mounts.find(row => row[4] === `/game/.lake/packages/${name}`)
      assert(mount?.[5].split(',').includes('ro'), `${id}: missing read-only ${name}`)
    }
    if (dependencies !== 'cslib') {
      execFileSync(wrapper, [dir, '--', 'test', '!', '-e', '.lake/packages/cslib'])
    }
  }
  const verification = entries.find(game => game.dependencies === 'cslib')
  if (!verification) return
  const modules = [
    'Algorithms.Lean.Sort.Insertion', 'Algorithms.Lean.TimeM', 'Computability.Automata.DA.Basic',
    ...['Basic', 'Bisimulation', 'Simulation', 'TraceEq'].map(name => `Foundations.Semantics.LTS.${name}`),
  ]
  execFileSync(wrapper, [`/app/server/bundled-games/${verification.id}`, '--', 'lake', 'env', 'lean', '--stdin'], {
    input: modules.map(name => `import Cslib.${name}\n`).join(''), timeout: 120_000,
  })
  console.log('Read-only shared libraries and Program Verification Cslib imports passed')
}

// A fresh bullet in NNG should show the base case, not Lean's recovery
// state (the successor case) or an error while the player is typing.
async function verifyInduction(instance) {
  const draft = await request(`${instance}/check`, {
    world: 'Addition', level: 1, difficulty: 2, inventory: [], trace: true,
    tactics: ['induction n with d hd', '·'],
  })
  assert.equal(draft.completedWithWarnings, false)
  assert.deepEqual(draft.steps.flatMap(s => s.diagnostics), [])
  assert.deepEqual(draft.steps[1].goals.map(g => g.userName), ['zero', 'succ'])
  assert.deepEqual(draft.steps[2].goals.map(g => g.type), ['0 + 0 = 0'])
  const bullet = draft.trace.frames.find(f => f.start[0] === 1)
  assert.deepEqual(bullet.before.map(i => draft.trace.goals[i].userName), ['zero'])
}

// Run a real nested proof on a fresh document, then repeat it in the same
// session. Log both timings; hosted-runner load is not a correctness gate.
async function verifyCongruence(instance) {
  const proof = {
    world: 'Congruence', level: 9, difficulty: 0, inventory: [], trace: true,
    tactics: [
      'unfold ModEq at *',
      'constructor',
      `· have h1 : m ∣ m * n := by
    exact dvd_mul_right_int m n
  exact dvd_trans_int m (m * n) (a - b) h1 h`,
      `· have h2 : n ∣ m * n := by
    have h21 : m * n = n * m := by ring
    rw [h21]
    exact dvd_mul_right_int n m
  exact dvd_trans_int n (m * n) (a - b) h2 h`,
    ],
  }
  const first = await request(`${instance}/check`, proof)
  assert.equal(first.completed, true)
  const {frames, goals} = first.trace
  const rewrite = frames.find(f => f.start[0] === 7 && f.start[1] === 6)
  assert.equal(goals[rewrite.before[0]].type, 'n ∣ m * n')
  assert.equal(goals[rewrite.after[0]].type, 'n ∣ n * m')
  assert.deepEqual(await request(`${instance}/check`, proof), first)
}

async function verifyCommunity(catalog) {
  const root = 'server/bundled-games'
  assert.deepEqual(JSON.parse(readFileSync(`${root}/community.json`, 'utf8')), ids)
  assert.deepEqual(catalog, ids)
  verifySharedLibraries()
  await inPairs(entries, async ({ id: name, smoke }) => {
    const files = readdirSync(`${root}/${name}/.lake/gamedata`)
    const world = smoke?.world ?? files.sort().map(f => /^level__(.+)__1\.json$/.exec(f)).find(Boolean)?.[1]
    assert.ok(world, `No first level: ${name}`)
    console.log(`Community game: ${name}, ${world}/1`)
    const level = await request(`/api/data/${name}/level/${encodeURIComponent(world)}/1`)
    assert.ok(level.module, `Missing Lean module: ${name}`)
    const { id } = await request(`/api/lean/start/${name}`, {})
    const instance = `/api/lean/instances/${id}`
    try {
      if (name === 'nng4') await verifyInduction(instance)
      if (name === 'number-theory') await verifyCongruence(instance)
      // Exercise the actual Lean RPC, not just the game metadata.
      const result = await request(`${instance}/check`, {
        world, level: 1, tactics: smoke?.tactics ?? [], difficulty: 2, inventory: [],
      })
      assert.ok(Array.isArray(result.steps), name)
      if (smoke) assert.equal(result.completed, true, name)
    } finally {
      await request(`${instance}/stop`, {})
    }
  })
}

try {
  for (let i = 0; i < 100; i++) {
    assert.equal(server.exitCode, null, 'App exited before becoming ready')
    if (await fetch(base + '/api/games').then(r => r.ok).catch(() => false)) break
    await delay(100)
  }
  const removed = await fetch(`${base}/api/import/fixture/remote/trigger`, { method: 'POST' })
  assert.equal(removed.status, 404)
  const catalog = await request('/api/games')
  const retired = 'compfiles-olympiad'
  assert(!existsSync(`server/bundled-games/${retired}`))
  assert.equal((await fetch(`${base}/api/data/${retired}/game`)).status, 404)
  await verifyCommunity(catalog)
  const metrics = await (await fetch('http://127.0.0.1:9091/metrics')).text()
  assert.match(metrics, /^lean4game_checks_active 0$/m)
  for (const result of ['completed', 'incomplete']) {
    assert.ok(metrics.includes(`lean4game_checks_total{result="${result}"} `))
    assert.ok(!metrics.includes(`lean4game_checks_total{result="${result}"} 0`))
  }
  assert.match(metrics, /^lean4game_check_duration_seconds_count [1-9]/m)
  console.log('Community catalog, level loads and Bubblewrap proof checks passed')
} finally {
  server.kill()
  await rm(games, { recursive: true, force: true })
}
