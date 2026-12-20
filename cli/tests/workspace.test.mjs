import assert from 'node:assert/strict'
import { once } from 'node:events'
import {
  link,
  mkdir,
  mkdtemp,
  readFile,
  readdir,
  rename,
  rm,
  symlink,
  writeFile,
} from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import test from 'node:test'

import {
  materialize,
  levelFiles,
  libraryFolder,
  loadWorkspace,
  openWorkspace,
  resolveLevel,
} from '../src/workspace.ts'

async function fixture(t) {
  const dir = await mkdtemp(join(tmpdir(), 'companion-'))
  const root = join(dir, 'game')
  const trust = join(dir, 'trust')
  const data = { worldSize: { HelloWorld: 2 } }
  const requests = []
  const api = createServer((req, res) => {
    requests.push([req.method, req.url])
    if (req.url.includes('/level/'))
      return res.end(
        JSON.stringify({
          title: 'Equality',
          descrFormat: 'example (h : x = y) : x = y := by',
        }),
      )
    res.end(JSON.stringify(data))
  }).listen(0, '127.0.0.1')
  await once(api, 'listening')
  t.after(async () => {
    api.close()
    await rm(dir, { recursive: true, force: true })
  })
  const server = `http://127.0.0.1:${api.address().port}`
  const open = () => openWorkspace(root, server, 'testgame', trust)
  return { dir, root, trust, data, requests, server, open }
}

test('open materializes only the starting proof and preserves visited paths', async t => {
  const { root, trust, requests, open, data } = await fixture(t)
  const workspace = await open()
  assert.deepEqual(await loadWorkspace(root, trust), workspace)
  assert.deepEqual(requests.map(([, path]) => path).sort(), [
    '/api/data/testgame/game',
    '/api/data/testgame/level/HelloWorld/1',
  ])
  const first = 'HelloWorld/01.leangame'
  assert.deepEqual(await resolveLevel(workspace, first), {
    world: 'HelloWorld',
    level: 1,
    path: first,
  })
  assert.equal(
    await resolveLevel(workspace, 'HelloWorld/02.leangame'),
    undefined,
  )
  await materialize(workspace, 'HelloWorld/02.leangame')
  assert.equal(
    (await resolveLevel(workspace, 'HelloWorld/02.leangame')).level,
    2,
  )
  assert.equal(
    await readFile(join(root, first), 'utf8'),
    '-- Level 1 · HelloWorld — Equality\n--\n-- example (h : x = y) : x = y := by\n\n',
  )
  const save = join(root, '.lean4game/progress.json')
  await writeFile(save, 'saved')
  await writeFile(join(root, first), 'rw [g]\n')
  data.worldSize.HelloWorld = 3
  requests.length = 0
  const updated = await open()
  assert.deepEqual(
    requests.map(([, url]) => url),
    ['/api/data/testgame/game'],
  )
  assert.equal(await readFile(join(root, first), 'utf8'), 'rw [g]\n')
  assert.equal(await readFile(save, 'utf8'), 'saved')
  assert.equal(await resolveLevel(updated, 'HelloWorld/03.leangame'), undefined)
})

test('refuse unrelated proofs even when they match a generated name', async t => {
  const { root, open } = await fixture(t)
  await mkdir(join(root, 'HelloWorld'), { recursive: true })
  const path = join(root, 'HelloWorld/02.leangame')
  await writeFile(path, 'unrelated')
  await assert.rejects(open(), /Refusing to adopt/)
  assert.equal(await readFile(path, 'utf8'), 'unrelated')
  await assert.rejects(readFile(join(root, 'HelloWorld/01.leangame')), {
    code: 'ENOENT',
  })
})

test('rejects an identity switch or edited manifest before any new request', async t => {
  const { root, trust, open, server, requests } = await fixture(t)
  await open()
  await assert.rejects(
    openWorkspace(root, server, 'another', trust),
    /another game/,
  )
  await assert.rejects(
    openWorkspace(root, server + '/new', 'testgame', trust),
    /another game/,
  )
  const path = join(root, '.lean4game/manifest.json')
  const manifest = JSON.parse(await readFile(path, 'utf8'))
  manifest.server = 'https://untrusted.invalid'
  manifest.files[0].path = '../other.leangame'
  await writeFile(path, JSON.stringify(manifest))
  await assert.rejects(loadWorkspace(root, trust), /Untrusted/)
  await assert.rejects(open(), /Untrusted/)
  assert.equal(requests.length, 2)
})

test('unregistered and renamed files never resolve; links cannot escape the workspace', async t => {
  const { dir, root, open } = await fixture(t)
  const workspace = await open()
  const first = join(root, 'HelloWorld/01.leangame')
  const outside = join(dir, 'other.leangame')
  await rename(first, outside)
  for (const name of [
    first,
    outside,
    '../other.leangame',
    'file.lean',
    'HelloWorld/3.leangame',
  ])
    assert.equal(await resolveLevel(workspace, name), undefined)
  await symlink(outside, first)
  await assert.rejects(resolveLevel(workspace, first), /Unsafe/)
  await assert.rejects(open(), /Unsafe/)
  await rm(first)
  await link(outside, first)
  await assert.rejects(resolveLevel(workspace, first), /Unsafe/)
  await rename(join(root, 'HelloWorld'), join(dir, 'moved'))
  await symlink(join(dir, 'moved'), join(root, 'HelloWorld'))
  await assert.rejects(
    resolveLevel(workspace, 'HelloWorld/02.leangame'),
    /Unsafe/,
  )
})

test('rejects invalid metadata before generating files', () => {
  for (const worldSize of [
    { '../World': 1 },
    { '.lean4game': 1 },
    { Hello: 1, hello: 2 },
    { World: 1.2 },
    { World: 10001 },
    {},
  ])
    assert.throws(() => levelFiles({ worldSize }))
  assert.equal(
    levelFiles({ worldSize: { 'Set theory': 1 } })[0].path,
    'Set%20theory/01.leangame',
  )
})

test('use a graph root, slug titles safely and retain old paths across metadata changes', async t => {
  const { data, open, requests, root } = await fixture(t)
  data.worldSize = { Last: 1, Start: 2 }
  data.worlds = {
    edges: [['Start', 'Last']],
    nodes: {
      Start: { levels: [{ title: 'The rfl tactic' }, { title: '../../rw' }] },
    },
  }
  const w = await open()
  assert.ok(requests.at(-1)[1].endsWith('Start/1'))
  assert.equal(w.files[1].path, 'Start/01_the_rfl_tactic.leangame')
  assert.equal(w.files[2].path, 'Start/02_rw.leangame')
  await assert.rejects(materialize(w, '../outside'), /registered/)
  await writeFile(join(root, w.files[1].path), 'rfl')
  data.worlds.nodes.Start.levels[0].title = 'Changed'
  assert.equal((await open()).files[1].path, w.files[1].path)
  assert.equal(await readFile(join(root, w.files[1].path), 'utf8'), 'rfl')
})


test('library accepts only stable game IDs and refuses existing symlinks', async t => {
  const { dir, root } = await fixture(t)
  assert.equal(await libraryFolder(dir, 'game'), root)
  for (const id of ['../other', 'alice/..', 'alice/a/b', 'alice/.hidden'])
    await assert.rejects(libraryFolder(dir, id), /Invalid game ID/)
  await symlink(dir, root)
  await assert.rejects(libraryFolder(dir, 'game'), /Unsafe workspace/)
})


test('reopening a trusted legacy game migrates its key and preserves the proof', async t => {
  const { root, trust, open } = await fixture(t)
  const workspace = await open()
  const proof = join(root, workspace.files[0].path)
  await writeFile(proof, 'rfl')
  const manifest = join(root, '.lean4game', 'manifest.json')
  const old = JSON.parse(await readFile(manifest, 'utf8'))
  const legacy = JSON.stringify({ ...old, version: 1, game: 'legacy/testgame' })
  const pin = join(trust, (await readdir(trust))[0])
  await writeFile(manifest, legacy)
  await assert.rejects(loadWorkspace(root, trust), /Untrusted/)
  await writeFile(pin, legacy)
  assert.equal((await open()).game, 'testgame')
  assert.equal(JSON.parse(await readFile(manifest, 'utf8')).version, 2)
  assert.equal(await readFile(manifest, 'utf8'), await readFile(pin, 'utf8'))
  assert.equal(await readFile(proof, 'utf8'), 'rfl')
})

test('a short ID reopens an existing trusted folder without moving the proof', async t => {
  const { dir, server, trust, requests } = await fixture(t)
  const old = join(dir, 'linearalgebragame')
  const workspace = await openWorkspace(old, server, 'linearalgebragame', trust)
  const proof = join(old, workspace.files[0].path)
  await writeFile(proof, 'rfl')
  requests.length = 0
  const folder = await libraryFolder(dir, 'linalg')
  assert.equal(folder, old)
  const current = await openWorkspace(folder, server, 'linalg', trust)
  assert.equal(current.game, 'linalg')
  assert.equal((await loadWorkspace(old, trust)).game, 'linalg')
  assert.equal(await readFile(proof, 'utf8'), 'rfl')
  assert.deepEqual(requests, [['GET', '/api/data/linalg/game']])
})
