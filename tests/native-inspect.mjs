// Discovery for editor plugins must not adopt arbitrary files or contact Lean.
import assert from 'node:assert/strict'
import { execFileSync, spawnSync } from 'node:child_process'
import { copyFileSync, mkdtempSync, renameSync, symlinkSync, appendFileSync } from 'node:fs'
import { join } from 'node:path'

const home = mkdtempSync('/tmp/inspect-')
const options = { env: { ...process.env, HOME: home }, encoding: 'utf8' }
const cli = (...args) => JSON.parse(execFileSync('lean4game', args, options))
const rejected = (...args) => {
  const result = spawnSync('lean4game', args, options)
  assert.equal(result.status, 2)
  assert.equal(result.stdout, '')
}
assert.deepEqual(cli('ls', '--json'), ['testgame'])
const library = join(home, 'Proofs #1 %')
const info = cli('open', 'testgame', '--workspace', library, '--json')
assert.equal(info.root, join(library, 'testgame'))
assert.equal(info.proof, join(info.root, 'HelloWorld/01_proof_api_fixture.leangame'))
assert.ok(info.files.includes('HelloWorld/02_second_proof_fixture.leangame'))
assert.deepEqual(cli('inspect', info.proof), info)
rejected('open', 'testgame', '--json', '--editor', 'nvim')
const other = join(info.root, 'HelloWorld/other.leangame')
copyFileSync(info.proof, other)
rejected('inspect', other)
renameSync(info.proof, other)
symlinkSync(other, info.proof)
rejected('inspect', info.proof)
renameSync(other, info.proof)
appendFileSync(join(info.root, '.lean4game/manifest.json'), ' ')
rejected('inspect', info.proof)
console.log('Trusted JSON open and offline proof discovery passed')
