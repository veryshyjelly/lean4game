import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import test from 'node:test'
import { setTimeout as delay } from 'node:timers/promises'

const request = (url, method = 'GET') =>
  fetch(`http://127.0.0.1:8000${url}`, { method })

// Exercise the production router, without a Lean install.
test('the play server reads installed games without managing them', async t => {
  const root = await mkdtemp(join(tmpdir(), 'lean4game-'))
  t.after(() => rm(root, { recursive: true, force: true }))
  const games = join(root, 'games')
  const config = join(root, 'config.json')
  const database = join(root, 'leangame.db')
  await writeFile(database, 'legacy data')
  await writeFile(config, JSON.stringify({ listImportedGames: true }))
  const server = spawn(process.execPath, ['server/dist/index.js'], {
    env: {
      ...process.env,
      NODE_ENV: 'production',
      HOST: '127.0.0.1',
      PORT: '8000',
      GAMES_DIR: games,
      CONFIG_PATH: config,
      DATABASE_PATH: database,
    },
    stdio: 'inherit',
  })
  t.after(async () => {
    if (server.kill()) await once(server, 'exit')
  })
  for (let i = 0; i < 100; i++) {
    assert.equal(server.exitCode, null)
    if (await request('/api/games').catch(() => false)) break
    await delay(50)
  }
  for (const [method, url] of [
    ['POST', '/api/import/fixture/remote/trigger'],
    ['GET', '/api/import/fixture/remote'],
    ['GET', '/api/load'],
    ['GET', '/'],
    ['GET', '/g/game'],
    ['GET', '/api/config'],
    ['GET', '/api/lean/instances/count'],
    ['GET', '/api/data/uninstalled/game'],
    ['POST', '/api/lean/start/uninstalled'],
  ]) {
    const response = await request(url, method)
    assert.equal(response.status, 404, `${method} ${url}`)
  }
  // Invalid input must fail before instance lookup, let alone scheduling Lean.
  const check = body =>
    fetch('http://127.0.0.1:8000/api/lean/instances/absent/check', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify(body),
    })
  const valid = {
    world: 'HelloWorld',
    level: 1,
    difficulty: 2,
    inventory: [],
    tactics: [],
  }
  assert.equal((await check(valid)).status, 404)
  for (const patch of [
    { world: '../other' },
    { world: 'x"' },
    { world: ' ' },
    { level: 0 },
    { level: 1.5 },
    { difficulty: 3 },
    { difficulty: '1' },
    { tactics: [null] },
    { inventory: [false] },
    { hovers: 1 },
  ]) {
    assert.equal((await check({ ...valid, ...patch })).status, 400)
  }
  const oversized = { ...valid, tactics: ['x'.repeat(102400)] }
  assert.equal((await check(oversized)).status, 413)
  const list = async () => (await request('/api/games')).json()
  assert.deepEqual(await list(), [])
  for (const id of ['robo', 'game', 'testgame', '.staging/private', 'realanalysisgame', 'logic']) {
    const dir = join(games, id, '.lake/gamedata')
    await mkdir(dir, { recursive: true })
    await writeFile(join(dir, 'game.json'), JSON.stringify({ name: id }))
  }
  await mkdir(join(games, 'incomplete'), { recursive: true })
  assert.deepEqual(await list(), ['analysis', 'game', 'logic', 'robo'])
  assert.deepEqual(await (await request('/api/data/analysis/game')).json(), {
    name: 'realanalysisgame',
  })
  assert.deepEqual(await (await request('/api/data/lean4game-logic/game')).json(), {
    name: 'logic',
  })
  assert.equal((await request('/api/data/old/game/game')).status, 404)
  assert.deepEqual(await (await request('/api/data/GAME/game')).json(), {
    name: 'game',
  })
  for (const path of ['/api/data/game/inventory', '/api/i18n/game/en', '/api/data/game/images/icon.png']) {
    const response = await request(path)
    assert.equal(response.status, 404)
    assert.deepEqual(await response.json(), { error: 'Not found' })
  }
  await writeFile(config, JSON.stringify({ listImportedGames: false }))
  assert.deepEqual(await list(), [])
  assert.equal((await request('/api/data/game/game')).status, 200)
  assert.equal((await request('/api/data/testgame/game')).status, 404)
  assert.equal(
    (await request('/api/lean/start/incomplete', 'POST')).status,
    404,
  )
  assert.equal(await readFile(database, 'utf8'), 'legacy data')
})
