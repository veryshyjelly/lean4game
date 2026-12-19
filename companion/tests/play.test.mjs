import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import test from 'node:test'

import { checkFile, readProgress, transcript } from '../src/play.ts'
import { openWorkspace } from '../src/workspace.ts'

async function game(t, onCheck) {
  const dir = await mkdtemp(join(tmpdir(), 'play-'))
  const root = join(dir, 'game')
  const requests = []
  const checks = []
  const api = createServer(async (req, res) => {
    requests.push(req.url)
    if (req.url.endsWith('/game'))
      return res.end(JSON.stringify({ worldSize: { World: 2 } }))
    if (req.url.includes('/level/'))
      return res.end(
        JSON.stringify({
          tactics: [{ name: 'rw', new: true }],
          theorems: [],
          definitions: [],
        }),
      )
    if (req.url.endsWith('/check')) {
      let raw = ''
      for await (const part of req) raw += part
      const input = JSON.parse(raw)
      checks.push(input)
      await onCheck?.(root, res)
      if (res.writableEnded) return
      const completed = input.level === 1
      const goals = completed
        ? []
        : [
            {
              type: 'True',
              hyps: [],
              hints: [
                { hidden: true, text: 'secret' },
                { hidden: false, text: 'visible' },
              ],
            },
          ]
      return res.end(
        JSON.stringify({ completed, steps: [{ goals, diagnostics: [] }] }),
      )
    }
    res.end(JSON.stringify({ id: 'test' }))
  }).listen(0, '127.0.0.1')
  await once(api, 'listening')
  t.after(async () => {
    api.close()
    await rm(dir, { recursive: true, force: true })
  })
  const workspace = await openWorkspace(
    root,
    `http://127.0.0.1:${api.address().port}`,
    'a/b',
    join(dir, 'trust'),
  )
  return { workspace, requests, checks, root }
}

const first = 'World/01.leangame'
const second = 'World/02.leangame'

test('check submits only the selected proof and keeps each level separate across reloads', async t => {
  const { workspace, requests, checks, root } = await game(t)
  await writeFile(join(root, first), 'rw [g]\n\nrw [h]')
  await writeFile(join(root, second), 'rfl')
  await assert.rejects(
    checkFile(workspace, 'unregistered.leangame'),
    /Unregistered/,
  )
  assert.equal(requests.length, 1)
  const solved = await checkFile(workspace, first)
  assert.match(transcript(solved), /Completed/)
  const other = await checkFile(workspace, second)
  assert.match(transcript(other), /Hint: visible/)
  assert.doesNotMatch(transcript(other), /secret/)
  assert.deepEqual(
    checks.map(({ level, tactics, inventory }) => [level, tactics, inventory]),
    [
      [1, ['rw [g]', 'rw [h]'], []],
      [2, ['rfl'], ['rw']],
    ],
  )
  const saved = await readProgress(workspace)
  assert.equal(saved.data.World[1].completed, true)
  assert.equal(saved.data.World[2].completed, false)
  assert.deepEqual(saved.inventory, ['rw'])
  assert.equal(requests.filter(path => path.endsWith('/stop')).length, 2)
})

test('a proof changed during checking cannot award completion', async t => {
  const { workspace, requests } = await game(t, root =>
    writeFile(join(root, first), 'changed'),
  )
  await assert.rejects(checkFile(workspace, first), /changed during check/)
  assert.deepEqual((await readProgress(workspace)).data, {})
  assert.ok(requests.at(-1).endsWith('/stop'))
})

test('keep malformed saves untouched and close Lean after a timeout', async t => {
  const { workspace, root, requests } = await game(t, (_, res) =>
    res.writeHead(504).end(),
  )
  await assert.rejects(checkFile(workspace, first), { status: 504 })
  assert.ok(requests.at(-1).endsWith('/stop'))
  const path = join(root, '.lean4game/progress.json')
  await writeFile(path, 'not JSON')
  const count = requests.length
  await assert.rejects(checkFile(workspace, first), /Invalid progress/)
  assert.equal(requests.length, count)
  assert.equal(await readFile(path, 'utf8'), 'not JSON')
})

test('a persistent player shares one instance and reveals hidden hints only on request', async t => {
  const { createPlayer, revealHint } = await import('../src/play.ts')
  const { workspace, requests } = await game(t)
  const player = createPlayer(workspace)
  await player.check(first)
  const current = await player.check(second)
  assert.doesNotMatch(transcript(current), /secret/)
  await revealHint(workspace, current)
  assert.match(transcript(current), /secret/)
  await assert.rejects(revealHint(workspace, current), /No further/)
  assert.match(transcript(await player.check(second)), /secret/)
  await player.keepAlive()
  await player.close()
  assert.equal(requests.filter(url => url.includes('/start/')).length, 1)
  assert.equal(requests.filter(url => url.endsWith('/stop')).length, 1)
  assert.deepEqual((await readProgress(workspace)).data.World[2].help, [0])
})

test('switching focus during a check suppresses the old completion', async t => {
  const { createPlayer } = await import('../src/play.ts')
  const started = Promise.withResolvers()
  const release = Promise.withResolvers()
  let initial = true
  const { workspace } = await game(t, async () => {
    if (initial) {
      initial = false
      started.resolve()
      await release.promise
    }
  })
  const player = createPlayer(workspace)
  const old = player.check(first)
  await started.promise
  const current = player.check(second)
  release.resolve()
  await assert.rejects(old)
  assert.equal((await current).file.level, 2)
  assert.equal((await readProgress(workspace)).data.World[1], undefined)
  await player.close()
})

test(
  'watch atomic saves, ignore unrelated files and focus via the private socket',
  { timeout: 6000 },
  async t => {
    const { rename } = await import('node:fs/promises')
    const { coordinator, requestFocus } = await import('../src/coordinator.ts')
    const { root, workspace, checks, requests } = await game(t)
    const trust = join(root, '..', 'trust')
    let next = Promise.withResolvers()
    const terminal = coordinator(workspace, view => {
      if (view.checked) next.resolve(view.path)
      if (view.error) next.reject(new Error(view.error))
    })
    try {
      await terminal.start(first, trust)
      assert.equal(await next.promise, first)
      const duplicate = coordinator(workspace, () => {})
      await assert.rejects(duplicate.start(first, trust), /already running/)
      await duplicate.close()
      next = Promise.withResolvers()
      await writeFile(join(root, 'World/other.leangame'), 'unrelated')
      await assert.rejects(
        requestFocus(workspace, 'World/other.leangame', trust),
        /Not a registered/,
      )
      assert.equal(await requestFocus(workspace, second, trust), second)
      assert.equal(await next.promise, second)
      next = Promise.withResolvers()
      await writeFile(join(root, 'World/tmp'), 'exact h')
      await rename(join(root, 'World/tmp'), join(root, first))
      assert.equal(await next.promise, first)
      assert.deepEqual(
        checks.map(c => [c.level, c.tactics]),
        [
          [1, []],
          [2, []],
          [1, ['exact h']],
        ],
      )
    } finally {
      await terminal.close()
    }
    assert.equal(requests.filter(url => url.endsWith('/stop')).length, 1)
  },
)
