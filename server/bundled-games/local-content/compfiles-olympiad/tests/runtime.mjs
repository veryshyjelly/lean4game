import assert from 'node:assert/strict'
import { execFileSync, spawn } from 'node:child_process'
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs'
import { addGameActivity, addImport, getGameActivity, getImportStats } from '../../../../dist/database/db.js'
import { setTimeout as delay } from 'node:timers/promises'
import { challengeBatches, proofs } from './proof-fixtures.mjs'

const game = 'local-content/compfiles-olympiad'
const expectImport = process.argv.includes('--populated')
const fixture = { owner: 'fixture', repo: 'existing' }
const fixtureMetadata = 'server/games/fixture/existing/.lake/gamedata/game.json'
const collision = `server/games/${game}/.lake/gamedata/game.json`
if (process.argv.includes('--seed-fixtures')) {
  for (const [file, title] of [[fixtureMetadata, 'Existing import'], [collision, 'Stale collision']]) {
    mkdirSync(new URL('.', new URL(file, `file://${process.cwd()}/`)), { recursive: true })
    writeFileSync(file, JSON.stringify({ title }), { flag: 'wx' })
  }
  addImport({ ...fixture, artifactId: 1, toolchain: 'fixture', fullyBuilt: true })
  addGameActivity({ ...fixture, language: 'en', preferredLanguage: 'en', sessions: 1, checks: 7, playSeconds: 42 })
  process.exit(0)
}
assert.notEqual(process.env.NO_BWRAP, 'true')
assert.equal(process.env.NODE_ENV, 'production')
const server = spawn(process.execPath, ['server/dist/index.js'], { stdio: 'inherit', env: { ...process.env, LEAN4GAME_METRICS: 'true' } })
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

function verifySharedLibraries(ids) {
  const verification = 'githubavailable/programverificationgame'
  const wrapper = '/app/server/scripts/bubblewrap.sh'
  for (const id of ids) {
    const dir = `/app/server/bundled-games/${id}`
    const packages = readFileSync(`/app/server/shared-lean/bindings/${id.replace('/', '+')}`, 'utf8').trim().split('\n')
    assert(packages.includes('mathlib'), id)
    assert.equal(packages.includes('cslib'), id === verification, id)
    for (const name of packages) {
      assert.deepEqual(readdirSync(`${dir}/.lake/packages/${name}`), [], `${id}: duplicate ${name}`)
    }
    const mounts = execFileSync(wrapper, [dir, '--', 'cat', '/proc/self/mountinfo'], { encoding: 'utf8' })
      .trim().split('\n').map(line => line.split(' '))
    for (const name of packages) {
      const mount = mounts.find(row => row[4] === `/game/.lake/packages/${name}`)
      assert(mount?.[5].split(',').includes('ro'), `${id}: missing read-only ${name}`)
    }
    if (id !== verification) {
      execFileSync(wrapper, [dir, '--', 'test', '!', '-e', '.lake/packages/cslib'])
    }
  }
  const modules = [
    'Algorithms.Lean.Sort.Insertion', 'Algorithms.Lean.TimeM', 'Computability.Automata.DA.Basic',
    ...['Basic', 'Bisimulation', 'Simulation', 'TraceEq'].map(name => `Foundations.Semantics.LTS.${name}`),
  ]
  execFileSync(wrapper, [`/app/server/bundled-games/${verification}`, '--', 'lake', 'env', 'lean', '--stdin'], {
    input: modules.map(name => `import Cslib.${name}\n`).join(''), timeout: 120_000,
  })
  console.log('Read-only shared libraries and Program Verification Cslib imports passed')
}

async function verifyCommunity(catalog) {
  const root = 'server/bundled-games'
  const ids = JSON.parse(readFileSync(`${root}/community.json`, 'utf8'))
  assert.equal(new Set(ids).size, 12)
  assert.ok(ids.includes('leanprover-community/nng4'))
  assert.deepEqual(catalog.map(({ owner, repo }) => `${owner}/${repo}`).sort(), [game, ...ids].sort())
  if (process.argv.includes('--shared')) verifySharedLibraries([game, ...ids])
  await inPairs(ids, async name => {
    const nng = name === 'leanprover-community/nng4'
    const files = readdirSync(`${root}/${name}/.lake/gamedata`)
    const world = nng ? 'Tutorial' : files.map(f => /^level__(.+)__1\.json$/.exec(f)).find(Boolean)?.[1]
    assert.ok(world, `No first level: ${name}`)
    console.log(`Community game: ${name}, ${world}/1`)
    const level = await request(`/api/data/${name}/level/${encodeURIComponent(world)}/1`)
    assert.ok(level.module, `Missing Lean module: ${name}`)
    const { id } = await request(`/api/lean/start/${name}`, {})
    const instance = `/api/lean/instances/${id}`
    try {
      // Exercise the actual Lean RPC, not just the landing-page metadata.
      const result = await request(`${instance}/check`, {
        world, level: 1, tactics: nng ? ['rfl'] : [], difficulty: 2, inventory: [], language: 'en',
      })
      assert.ok(Array.isArray(result.steps), name)
      if (nng) assert.equal(result.completed, true, name)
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
  if (process.env.LEAN4GAME_DISABLE_IMPORTS === 'true') {
    const response = await fetch(`${base}/api/import/fixture/remote/trigger`, { method: 'POST' })
    assert.equal(response.status, 403)
  }
  const catalog = await request('/api/games')
  assert.equal(catalog.filter(({ owner, repo }) => `${owner}/${repo}` === game).length, 1)
  if (process.argv.includes('--catalog')) await verifyCommunity(catalog)
  if (expectImport) {
    assert.ok(catalog.some(({ owner, repo }) => owner === 'fixture' && repo === 'existing'))
    assert.equal((await request('/api/data/fixture/existing/game')).title, 'Existing import')
    assert.equal(JSON.parse(readFileSync(collision, 'utf8')).title, 'Stale collision')
    assert.equal(getImportStats().get('fixture/existing')?.importCount, 1)
    assert.ok(getGameActivity().some(row => row.owner === fixture.owner && row.repo === fixture.repo && row.checks === 7))
  }
  const metadata = await request(`/api/data/${game.toUpperCase()}/game`)
  assert.equal(metadata.title, 'Compfiles Olympiad')
  for (const [world, { title }] of Object.entries(proofs)) {
    assert.equal((await request(`/api/data/${game}/level/${world}/2`)).title, title)
  }
  const cases = [{ world: 'NumberTheory', level: 1, tactics: ['use 0'], incomplete: true }]
  for (const [world, { warmup, challenge }] of Object.entries(proofs)) {
    cases.push({ world, level: 1, tactics: warmup }, { world, level: 2, tactics: challenge.map(([tactic]) => tactic) })
  }
  for (const [world, fixtures] of Object.entries(challengeBatches)) {
    for (const fixture of fixtures) cases.push({ ...fixture, world })
  }
  const instances = []
  const lanes = process.argv.includes('--catalog') ? 2 : 1
  await inPairs(Array.from({ length: lanes }, (_, i) => i), async lane => {
    const { id } = await request(`/api/lean/start/${game}`, {})
    instances.push(id)
    try {
      for (let i = lane; i < cases.length; i += lanes) {
        const { world, level, title, tactics, incomplete } = cases[i]
        if (title !== undefined) assert.equal((await request(`/api/data/${game}/level/${world}/${level}`)).title, title)
        const proof = await request(`/api/lean/instances/${id}/check`, {
          world, level, tactics, difficulty: 2, inventory: [], language: 'en',
        })
        if (incomplete) {
          assert.equal(proof.completed, false)
          assert.equal(proof.completedWithWarnings, false)
        } else {
          assert.ok(proof.completed, `${world}/${level}: ${JSON.stringify(proof.steps.flatMap(step => step.diagnostics))}`)
        }
      }
    } finally {
      await request(`/api/lean/instances/${id}/stop`, {})
    }
  })
  const metrics = await (await fetch('http://127.0.0.1:9091/metrics')).text()
  assert.match(metrics, /^lean4game_checks_active 0$/m)
  for (const result of ['completed', 'incomplete']) {
    assert.ok(metrics.includes(`lean4game_checks_total{result="${result}"} `))
    assert.ok(!metrics.includes(`lean4game_checks_total{result="${result}"} 0`))
  }
  assert.match(metrics, /^lean4game_check_duration_seconds_count [1-9]/m)
  for (const id of instances) assert.ok(!metrics.includes(id))
  console.log('Bundled Compfiles catalog, level loads and Bubblewrap proof checks passed')
} finally {
  server.kill()
}
