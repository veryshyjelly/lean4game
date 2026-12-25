// Use a fresh home and only the loopback TestGame server. No session is needed.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { appendFileSync, chmodSync, mkdtempSync, readdirSync, readFileSync } from 'node:fs'
import { join } from 'node:path'

const home = mkdtempSync('/tmp/doctor-')
const env = { ...process.env, HOME: home, XDG_CONFIG_HOME: join(home, 'settings') }
let cwd = home
function run(code, ...args) {
  const result = spawnSync('lean4game', args, {env, cwd, encoding:'utf8', timeout:10000})
  assert.equal(result.status, code, `${result.stdout}\n${result.stderr}`)
  return result.stdout
}
function doctor(code, ...args) {
  const report = JSON.parse(run(code, 'doctor', '--json', ...args))
  assert.equal(report.ok, code === 0)
  return Object.fromEntries(report.checks.map(c => [c.name, c]))
}
assert.equal(doctor(0, '--offline').server.status, 'skip')
assert.match(doctor(0).server.detail, /1 game/)
assert.deepEqual(readdirSync(home), [])
assert.doesNotMatch(JSON.stringify(doctor(1, '--server', 'https://user:secret@example.org')), /secret/)
run(0, 'config', '--server', 'http://127.0.0.1:1')
const before = run(0, 'config')
assert.equal(doctor(1).server.status, 'fail')
const server = 'http://127.0.0.1:8000'
assert.equal(doctor(0, '--server', server).server.status, 'ok')
assert.equal(run(0, 'config'), before)
const info = JSON.parse(run(0, 'open', 'testgame', '--json', '--server', server))
cwd = info.root
const trust = join(home, '.lean4game')
const pins = readdirSync(trust, {recursive:true})
const manifest = join(cwd, '.lean4game/manifest.json')
const original = readFileSync(manifest)
assert.match(doctor(0).session.detail, /No editor/)
assert.deepEqual(readFileSync(manifest), original)
assert.deepEqual(readdirSync(trust, {recursive:true}), pins)
chmodSync(trust, 0o777)
assert.equal(doctor(1, '--offline').trust.status, 'fail')
chmodSync(trust, 0o700)
appendFileSync(manifest, ' ')
assert.equal(doctor(1, '--offline').workspace.status, 'fail')
console.log('Read-only doctor, trust, server selection and failures passed')
