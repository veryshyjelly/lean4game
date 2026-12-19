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
