// Exercise a real fork (nng4 → logic, proofs) with identical relative proof paths
// backed by the single-slot fixture. Record which game receives each revision.
import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { existsSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs'
import { createServer } from 'node:http'
import { join } from 'node:path'
import { setTimeout as sleep } from 'node:timers/promises'

const home = mkdtempSync('/tmp/game-map-')
const env = { ...process.env, HOME: home, TERM: 'xterm-256color', PATH: `${home}:${process.env.PATH}` }
const calls = []
let active
let failFirstLevel = true
const relay = createServer(async (req, res) => {
  if (req.url === '/api/games') return res.end(JSON.stringify(['nng4', 'logic', 'proofs', 'unavailable']))
  if (req.url.includes('/unavailable/')) { res.writeHead(503).end(); return }
  if (failFirstLevel && req.url.startsWith('/api/data/nng4/level/')) {
    failFirstLevel = false
    res.writeHead(502).end()
    return
  }
  const chunks = []
  for await (const chunk of req) chunks.push(chunk)
  const body = chunks.length ? Buffer.concat(chunks) : undefined
  if (req.url.includes('/start/')) active = req.url.split('/').pop()
  calls.push([active, req.url, body ? JSON.parse(body) : {}])
  const response = await fetch('http://127.0.0.1:8000' + req.url.replace(/\/(nng4|logic|proofs)\b/, '/testgame'), {
    method: req.method, body, headers: { 'Content-Type': 'application/json' },
  })
  res.writeHead(response.status, { 'Content-Type': 'application/json' })
  res.end(await response.text())
})
relay.listen(0, '127.0.0.1')
await once(relay, 'listening')
const server = `http://127.0.0.1:${relay.address().port}`
const root = join(home, 'Library #1')
const run = async (cmd, args) => {
  const proc = spawn(cmd, args, { cwd: home, env, stdio: 'inherit', timeout: 50000 })
  assert.equal((await once(proc, 'exit'))[0], 0, cmd)
}
async function terminal(command, test) {
  const child = spawn('script', ['-qefc', `stty cols 60 rows 22; exec ${command}`, '/dev/null'], { cwd: home, env })
  let log = ''
  child.stdout.setEncoding('utf8').on('data', s => { log += s })
  child.stderr.pipe(process.stderr)
  const end = once(child, 'exit')
  const timer = setTimeout(() => child.kill(), 35000)
  try {
    await test(async text => {
      const deadline = Date.now() + 14000
      while (!log.includes(text)) {
        assert.ok(child.exitCode === null && Date.now() < deadline, `Expected ${text}: ${JSON.stringify(log.slice(-1000))}`)
        await sleep(20)
      }
      log = ''
    }, keys => child.stdin.write(keys))
    assert.equal((await end)[0], 0)
    assert.ok(log.includes('\x1b[?1049l'), 'did not restore terminal')
  } finally { clearTimeout(timer); child.kill() }
}
try {
  await run('lean4game', ['config', '--server', server, '--workspace', root])
  await terminal('lean4game', async (expect, send) => {
    await expect('┴') // the two children share one parent
    send('q')
  })
  assert.ok(!existsSync(root) && !existsSync(join(home, '.lean4game')))
  assert.ok(!calls.some(([, route]) => route.includes('/lean/')))
  writeFileSync(join(home, 'zed'), '#!/bin/sh\nprintf "%s\\n" "$@" > "$HOME/editor-args"\n', { mode: 0o755 })
  await terminal('lean4game open', async (expect, send) => {
    await expect('1 world · 0/2')
    send('/logic\r')
  })
  const proof = join(root, 'logic/HelloWorld/01_proof_api_fixture.leangame')
  assert.deepEqual(readFileSync(join(home, 'editor-args'), 'utf8').trim().split('\n'), [root, proof])
  assert.ok(!existsSync(join(root, 'nng4')))
  assert.ok(!calls.some(([, route]) => route.includes('/lean/')))
  writeFileSync(proof, 'rw [g]\nrw [h]\n')
  await terminal('lean4game', async (expect, send) => {
    await expect('GAME MAP')
    send('\r') // last game, not the root of the graph
    await expect('Completed')
    send('3')
    await expect('‹ Games')
    send('\x1b[<0;5;5M\x1b[<0;5;5m') // click the Games breadcrumb
    await expect('GAME MAP')
    send('/unavailable\r')
    await expect('503')
    send('\x1b')
    await expect('nng4')
    send('/nng4\r')
    await expect('502')
    assert.ok(!existsSync(join(root, 'nng4/.lean4game')))
    send('\r') // retry the same selection after the temporary failure
    await expect('WORLD')
    send('1')
    await expect('⊢ x + x = y')
    send('g')
    await expect('1/2')
    send('\x1b[<0;16;6M\x1b[<0;16;6m') // click the saved score under logic
    await expect('WORLD')
    send('1')
    await expect('Completed')
    send('q')
  })
  assert.equal(readFileSync(proof, 'utf8'), 'rw [g]\nrw [h]\n')
  const saved = id => JSON.parse(readFileSync(join(root, id, '.lean4game/progress.json'))).data.HelloWorld[1]
  assert.equal(saved('logic').completed, true)
  assert.equal(saved('nng4').completed, false)
  assert.deepEqual(calls.filter(([, p]) => p.includes('/start/')).map(([game]) => game), ['logic', 'nng4', 'logic'])
  console.log('Game map launch, cancel, Zed worktree, resume, failed selection and one-slot round trip passed')
  env.L4G_LIBRARY = join(home, 'Neovim #2')
  await run('lean4game', ['config', '--workspace', env.L4G_LIBRARY])
  await run('nvim', ['--headless', '--clean', '--cmd', 'set columns=142 lines=42 nohidden',
    '--cmd', 'set runtimepath^=/app/lean4game.nvim',
    '--cmd', 'autocmd VimEnter * ++once luafile /app/tests/native-nvim-games.lua'])
  const checks = calls.filter(([, p]) => p.endsWith('/check'))
  assert.ok(checks.some(([game, , data]) => game === 'nng4' && data.tactics.length === 1))
  assert.ok(checks.every(([game, , data]) => game !== 'nng4' || data.tactics.length <= 1))
  assert.ok(checks.every(([game, , data]) => game !== 'logic' || data.tactics.length !== 1))
} finally { relay.close() }
