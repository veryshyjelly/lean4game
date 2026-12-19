import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { mkdtemp, readFile, rename, rm, writeFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import test from 'node:test'
import { fileURLToPath } from 'node:url'

import { createMessageConnection } from 'vscode-jsonrpc/node'

import { coordinator, requestCommand, requestFocus } from '../src/coordinator.ts'
import {
  checkFile,
  readProgress,
  transcript,
  createPlayer,
  revealHint,
} from '../src/play.ts'
import { materialize, openWorkspace } from '../src/workspace.ts'

async function game(t, onCheck) {
  const dir = await mkdtemp(join(tmpdir(), 'play-'))
  const root = join(dir, 'game')
  const requests = []
  const checks = []
  const api = createServer(async (req, res) => {
    requests.push(req.url)
    if (req.url.endsWith('/game'))
      return res.end(JSON.stringify({ worldSize: { World: 2 } }))
    if (req.url.endsWith('/doc/tactic/rw'))
      return res.end(JSON.stringify({ content: 'Rewrite a goal' }))
    if (req.url.includes('/level/'))
      return res.end(
        JSON.stringify({
          descrFormat: 'example : True := by',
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
  await materialize(workspace, second)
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
  assert.equal(requests.length, 3)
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

test(
  'terminal retries a failed check, follows saves and exits cleanly',
  { timeout: 10000 },
  async t => {
    let offline = true
    const { root, requests } = await game(t, (_, res) => {
      if (offline) {
        offline = false
        res.writeHead(504).end()
      }
    })
    const home = join(root, '..')
    await rename(join(home, 'trust'), join(home, '.lean4game'))
    const child = spawn(
      process.execPath,
      [fileURLToPath(new URL('../src/cli.ts', import.meta.url)), 'tui'],
      { cwd: root, env: { ...process.env, HOME: home } },
    )
    t.after(() => child.kill())
    const exited = once(child, 'exit')
    child.stdout.setEncoding('utf8')
    const stream = child.stdout[Symbol.asyncIterator]()
    async function waitFor(message) {
      let output = ''
      while (!output.includes(message)) {
        const { done, value } = await stream.next()
        assert.ok(!done, `Missing ${message}: ${output}`)
        output += value
      }
      return output
    }
    const send = line => child.stdin.write(line + '\n')
    await waitFor('Check failed:')
    send('retry')
    await waitFor('Completed')
    send('prev')
    await waitFor('First level in this game.')
    send('next')
    await waitFor('Hint: visible')
    send('next')
    await waitFor('Last level in this game.')
    send('prev')
    await waitFor('✓ Completed')
    send('inventory rw')
    await waitFor('Tactics: rw')
    await writeFile(join(root, second), 'rfl')
    assert.doesNotMatch(await waitFor('Hint: visible'), /secret/)
    send('hint')
    await waitFor('Hint: secret')
    send('levels')
    await waitFor('✓ World/01.leangame')
    send('quit')
    assert.equal((await exited)[0], 0)
    assert.ok(requests.at(-1).endsWith('/stop'))
  },
)

test('live previews do not unlock levels and matching saves reuse the check', async t => {
  const { workspace, root, checks } = await game(t)
  const player = createPlayer(workspace)
  const live = await player.check(first, 'exact h')
  assert.ok(live.unsaved)
  assert.equal((await readProgress(workspace)).data.World, undefined)
  await writeFile(join(root, first), 'exact h')
  const saved = await player.check(first, 'exact h')
  assert.ok(!saved.unsaved)
  assert.ok((await readProgress(workspace)).data.World[1].completed)
  assert.equal(checks.length, 1)
  await player.close()
})

test(
  'editor owns live text across terminal attach, disk writes and detach',
  { timeout: 6000 },
  async t => {
    const { root, workspace, checks, requests } = await game(t)
    const trust = join(root, '..', 'trust')
    let next = Promise.withResolvers()
    const editor = coordinator(
      workspace,
      v => {
        if (v.checked) next.resolve(v)
      },
      'editor',
    )
    const attached = Promise.withResolvers()
    const terminal = coordinator(workspace, v => {
      if (v.checked) attached.resolve(v)
    })
    await editor.start(undefined, trust)
    await editor.edit({ path: first, buffer: { text: 'rfl', version: 2 } })
    await editor.edit({ path: first, buffer: { text: 'stale', version: 1 } })
    assert.equal((await next.promise).version, 2)
    await terminal.start(undefined, trust)
    assert.equal((await attached.promise).checked.text, 'rfl')
    await writeFile(join(root, first), 'external change')
    await new Promise(resolve => setTimeout(resolve, 700))
    assert.equal(checks.length, 1)
    await terminal.close()
    assert.ok(!requests.some(url => url.endsWith('/stop')))
    next = Promise.withResolvers()
    await writeFile(join(root, first), 'rfl')
    await editor.edit({ path: first, save: true })
    assert.equal((await next.promise).checked.unsaved, false)
    await editor.close()
    assert.equal(checks.length, 1)
    assert.equal(requests.filter(url => url.endsWith('/stop')).length, 1)
  },
)

for (const withTerminal of [false, true])
  test(
    `stdio LSP with terminal=${withTerminal} checks only registered versions and recovers expired sessions`,
    { timeout: 6500 },
    async t => {
      let expired = true
      const { root, workspace, checks, requests } = await game(t, (_, res) => {
        if (expired) {
          expired = false
          return res.writeHead(404).end()
        }
        res.end(
          JSON.stringify({
            completed: false,
            steps: [
              {
                goals: [],
                diagnostics: [
                  { severity: 2, line: 0, character: 5, message: 'restricted' },
                ],
              },
            ],
          }),
        )
      })
      const home = join(root, '..')
      const trust = join(home, '.lean4game')
      await rename(join(home, 'trust'), trust)
      const commands = []
      const terminal = coordinator(workspace, () => {}, 'terminal', undefined, async name => {
        commands.push(name)
      })
      if (withTerminal) await terminal.start(second, trust)
      const child = spawn(
        process.execPath,
        [
          fileURLToPath(new URL('../src/cli.ts', import.meta.url)),
          'lsp',
          '/host',
        ],
        {
          cwd: root,
          env: { ...process.env, HOME: home },
          stdio: ['pipe', 'pipe', 'inherit'],
        },
      )
      t.after(() => child.kill())
      const exited = once(child, 'exit')
      const rpc = createMessageConnection(child.stdout, child.stdin)
      const result = Promise.withResolvers()
      rpc.onNotification('textDocument/publishDiagnostics', p =>
        result.resolve(p),
      )
      rpc.listen()
      const shown = Promise.withResolvers()
      rpc.onRequest('window/showDocument', params => {
        shown.resolve(params)
        return { success: true }
      })
      const { capabilities } = await rpc.sendRequest('initialize', {
        capabilities: { window: { showDocument: { support: true } } },
      })
      assert.equal(capabilities.textDocumentSync.change, 1)
      await rpc.sendNotification('initialized', {})
      const uri = `file:///host/${first}`
      for (const name of ['other.lean', 'World/other.leangame', first])
        await rpc.sendNotification('textDocument/didOpen', {
          textDocument: {
            uri: `file:///host/${name}`,
            version: 1,
            text: '𝔸 \\dvd suffix',
          },
        })
      assert.deepEqual(capabilities.completionProvider.triggerCharacters, ['\\'])
      const symbols = await rpc.sendRequest('textDocument/completion', {
        textDocument: { uri }, position: { line: 0, character: 7 },
      })
      assert.equal(symbols.isIncomplete, true)
      assert.deepEqual(symbols.items[0].textEdit, {
        range: { start: { line: 0, character: 3 }, end: { line: 0, character: 7 } },
        newText: '∣',
      })
      for (const version of [3, 2])
        await rpc.sendNotification('textDocument/didChange', {
          textDocument: { uri, version },
          contentChanges: [{ text: version === 3 ? '\n    𝔸 rw' : 'stale' }],
        })
      const p = await result.promise
      assert.equal(p.version, 3)
      assert.ok(capabilities.executeCommandProvider.commands.includes('lean4game.next'))
      const execute = command => rpc.sendRequest('workspace/executeCommand', { command })
      await assert.rejects(execute('lean4game.quit'), /Expected a dock command/)
      if (withTerminal) {
        await execute('lean4game.inventory')
        await execute('lean4game.next')
        assert.deepEqual(commands, ['inventory', 'next'])
      } else await assert.rejects(execute('lean4game.next'), /Start lean4game/)
      const at = { textDocument: { uri }, position: { line: 1, character: 8 } }
      assert.equal(
        (await rpc.sendRequest('textDocument/completion', at))[0].label,
        'rw',
      )
      assert.equal(
        (await rpc.sendRequest('textDocument/hover', at)).contents.value,
        'Rewrite a goal',
      )
      assert.equal(p.uri, uri)
      assert.equal(p.diagnostics[0].severity, 2)
      assert.deepEqual(p.diagnostics[0].range.start, { line: 1, character: 7 })
      assert.ok(
        checks.filter(c => c.level === 1).every(c => c.tactics[0] === '𝔸 rw'),
      )
      assert.equal(requests.filter(u => u.includes('/start/')).length, 2)
      const actionParams = {
        textDocument: { uri },
        context: { diagnostics: [] },
      }
      const [action] = await rpc.sendRequest(
        'textDocument/codeAction',
        actionParams,
      )
      assert.equal(action.title, 'Insert level question')
      const [change] = action.edit.documentChanges
      assert.deepEqual(change.textDocument, { uri, version: 3 })
      const [edit] = change.edits
      assert.deepEqual(edit.range, {
        start: { line: 0, character: 0 },
        end: { line: 0, character: 0 },
      })
      assert.match(edit.newText, /-- example : True := by/)
      const mapped = Promise.withResolvers()
      rpc.onNotification('textDocument/publishDiagnostics', msg => {
        if (msg.version === 4 && msg.diagnostics.length) mapped.resolve(msg)
      })
      await rpc.sendNotification('textDocument/didChange', {
        textDocument: { uri, version: 4 },
        contentChanges: [{ text: edit.newText + '\n    𝔸 rw' }],
      })
      assert.deepEqual(
        await rpc.sendRequest('textDocument/codeAction', actionParams),
        [],
      )
      assert.deepEqual((await mapped.promise).diagnostics[0].range.start, {
        line: edit.newText.split('\n').length,
        character: 7,
      })
      assert.deepEqual(checks.at(-1).tactics, ['𝔸 rw'])
      await requestFocus(workspace, second, trust)
      assert.deepEqual(await shown.promise, {
        uri: `file:///host/${second}`,
        takeFocus: true,
      })
      await rpc.sendRequest('shutdown')
      await rpc.sendNotification('exit')
      assert.equal((await exited)[0], 0)
      rpc.dispose()
      if (withTerminal) {
        assert.ok(!requests.some(u => u.endsWith('/stop')))
        await terminal.close()
      }
      assert.equal(requests.filter(u => u.endsWith('/stop')).length, 1)
    },
  )

test(
  'interactive dock changes tabs and level, reveals hints and restores the terminal',
  { timeout: 9000 },
  async t => {
    const { root, workspace } = await game(t)
    const home = join(root, '..')
    const trust = join(home, '.lean4game')
    await rename(join(home, 'trust'), trust)
    const cli = fileURLToPath(new URL('../src/cli.ts', import.meta.url))
    const child = spawn(
      'script',
      ['-qec', `stty rows 22 cols 40; exec node '${cli}' tui`, '/dev/null'],
      {
        cwd: root,
        env: {
          ...process.env,
          HOME: home,
          TERM: 'xterm-256color',
          NO_COLOR: '1',
        },
      },
    )
    t.after(() => child.kill())
    const exited = once(child, 'exit')
    child.stdout.setEncoding('utf8')
    const stream = child.stdout[Symbol.asyncIterator]()
    async function waitFor(message) {
      let output = ''
      while (!output.includes(message)) {
        const { done, value } = await stream.next()
        assert.ok(!done, `Missing ${message}: ${output}`)
        output += value
      }
      return output
    }
    const initial = await waitFor('✓ Completed')
    assert.ok(initial.startsWith('\x1b[?1049h'))
    assert.match(initial, /\[1 Chat\] 2 Inventory  3 Map/)
    assert.ok(initial.includes('\x1b[?1000h\x1b[?1006h'))
    const click = (x, y) =>
      child.stdin.write(`\x1b[<0;${x};${y}M\x1b[<0;${x};${y}m`)
    const send = name => requestCommand(workspace, name, trust)
    await send('inventory')
    await waitFor('[2 Inventory]')
    await send('cycle')
    await waitFor('[3 Map]')
    await send('chat')
    await waitFor('[1 Chat]')
    await send('next')
    await waitFor('WORLD / 02')
    await send('previous')
    await waitFor('✓ Completed')
    click(15, 2)
    const inventory = await waitFor('rw  Rewrite using an equality')
    assert.match(inventory, /WORLD \/ 01/)
    assert.match(inventory, /✓ Completed/)
    click(5, 11)
    await waitFor('Rewrite a goal')
    click(6, 21)
    await waitFor('rw  Rewrite using an equality')
    click(6, 21)
    await waitFor('/ ▏')
    child.stdin.write('zzz')
    await waitFor('/ zzz▏')
    click(26, 2)
    await waitFor('[3 Map]')
    click(6, 12)
    const chat = await waitFor('[h] Show hint')
    assert.match(chat, /WORLD \/ 02/)
    assert.doesNotMatch(chat, /secret/)
    click(5, 21)
    await waitFor('secret')
    child.stdin.write('3')
    await waitFor('[3 Map]')
    child.stdin.write('\x1b[A\r')
    await waitFor('✓ Completed')
    child.stdin.write('q')
    await waitFor('\x1b[?1006l\x1b[?1000l\x1b[0m\x1b[?25h\x1b[?1049l')
    assert.equal((await exited)[0], 0)
  },
)

test(
  'resume materialized proof and saved hints across coordinator restarts',
  { timeout: 5000 },
  async t => {
    const { workspace, root } = await game(t)
    const trust = join(root, '..', 'trust')
    await rm(join(root, second))
    for (let i = 0; i < 2; i++) {
      const ready = Promise.withResolvers()
      const service = coordinator(workspace, v => {
        if (v.checked?.file.level === 2) ready.resolve(v.checked)
        if (v.error) ready.reject(new Error(v.error))
      })
      try {
        if (!i) {
          await checkFile(workspace, first)
          await service.start(second, trust)
        } else await service.start(undefined, trust)
        const checked = await ready.promise
        if (!i) await revealHint(workspace, checked)
        else assert.match(transcript(checked), /secret/)
      } finally {
        await service.close()
      }
    }
  },
)
