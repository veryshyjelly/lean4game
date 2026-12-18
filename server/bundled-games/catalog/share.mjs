// Build-time only. Keep Lake's package paths intact; Bubblewrap fills the
// empty directories from the immutable shared tree when a game starts.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { copyFileSync, mkdirSync, readFileSync, realpathSync, cpSync, rmSync, statSync, writeFileSync } from 'node:fs'

const bundled = '/app/server/bundled-games'
const root = '/app/server/shared-lean'
const verification = 'githubavailable/programverificationgame'
const initialize = process.argv[2] === 'seed'
const read = file => readFileSync(file, 'utf8').trim()

function lock(dir) {
  const data = JSON.parse(read(`${dir}/lake-manifest.json`))
  assert.equal(data.packagesDir, '.lake/packages')
  const packages = new Map()
  for (const { inherited, inputRev, ...pkg } of data.packages) {
    // A direct tag and an inherited commit can resolve to the same package.
    // Compare every resolved field, including the full revision and origin.
    assert(!packages.has(pkg.name), `Duplicate package: ${pkg.name}`)
    packages.set(pkg.name, pkg)
  }
  return packages
}

if (initialize) {
  mkdirSync(root)
  mkdirSync(`${root}/packages`)
  mkdirSync(`${root}/bindings`)
  for (const file of ['lean-toolchain', 'lake-manifest.json']) {
    copyFileSync(`/seed/judge/${file}`, `${root}/${file}`)
  }
} else {
  assert.equal(process.argv[2], 'catalog')
}
const shared = lock(root)
assert(shared.has('mathlib') && shared.has('cslib'))
for (const [name, pkg] of shared) {
  assert.match(name, /^[A-Za-z0-9_-]+$/)
  assert.equal(pkg.type, 'git')
  if (initialize) {
    const dir = `${root}/packages/${name}`
    cpSync(`/seed/judge/.lake/packages/${name}`, dir, { recursive: true, verbatimSymlinks: true })
    assert.equal(execFileSync('git', ['-C', dir, 'rev-parse', 'HEAD'], { encoding: 'utf8' }).trim(), pkg.rev)
  }
}
const ids = initialize ? [] : JSON.parse(read(`${bundled}/community.json`))
if (!initialize) assert(ids.includes(verification))
for (const id of ids) {
  assert.match(id, /^[a-z0-9-]+\/[a-z0-9-]+$/)
  const game = `${bundled}/${id}`
  assert.equal(realpathSync(game), game)
  assert.equal(read(`${game}/lean-toolchain`), read(`${root}/lean-toolchain`), id)
  const packages = lock(game)
  assert.equal(packages.has('cslib'), id === verification, `Review Cslib usage: ${id}`)
  const mounts = []
  for (const [name, pkg] of shared) {
    if (name === 'cslib' && id !== verification) continue
    assert.deepEqual(packages.get(name), pkg, `Incompatible ${name} in ${id}`)
    mounts.push(name)
  }
  for (const name of mounts) {
    const dir = `${game}/.lake/packages/${name}`
    assert.equal(realpathSync(dir), dir, `Unexpected package path in ${id}`)
    // Same RUN as extraction: duplicates never enter a committed layer.
    rmSync(dir, { recursive: true })
    mkdirSync(dir)
  }
  writeFileSync(`${root}/bindings/${id.replace('/', '+')}`, mounts.join('\n') + '\n', { flag: 'wx' })
}
for (const [pkg, module] of [['mathlib', 'Mathlib'], ['cslib', 'Cslib']]) {
  assert(statSync(`${root}/packages/${pkg}/.lake/build/lib/lean/${module}.olean`).size > 0)
}
