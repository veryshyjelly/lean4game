// Build-time only. Resolve all dependencies against one read-only base, then
// leave empty mount points for the subset each sandbox is allowed to see.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { mkdirSync, readFileSync, readdirSync, realpathSync, statSync, symlinkSync, unlinkSync, writeFileSync } from 'node:fs'

const base = '/judge'
const root = '/app/server/bundled-games'
const bindings = '/app/server/bindings'
const read = path => readFileSync(path, 'utf8').trim()
const toolchain = read(`${base}/lean-toolchain`)
function lock(dir) {
  const manifest = JSON.parse(read(`${dir}/lake-manifest.json`))
  assert.equal(manifest.packagesDir, '.lake/packages')
  const packages = new Map()
  for (const { inherited, inputRev, ...pkg } of manifest.packages) {
    // Direct tags and inherited pins may resolve to the same revision.
    assert.match(pkg.name, /^[A-Za-z0-9_-]+$/)
    assert(!packages.has(pkg.name), `Duplicate ${pkg.name} in ${dir}`)
    packages.set(pkg.name, pkg)
  }
  return packages
}
const shared = lock(base)
for (const [name, pkg] of lock('/app/server/lean')) {
  assert.deepEqual(shared.get(name), pkg, `Incompatible ${name} in GameServer`)
}
const ids = JSON.parse(read(`${root}/community.json`))
assert.deepEqual(ids, readdirSync(root).filter(name => name !== 'community.json').sort())
const games = ids.map(id => {
  assert.match(id, /^[a-z0-9-]+$/)
  const dir = `${root}/${id}`
  assert.equal(realpathSync(dir), dir)
  assert.equal(read(`${dir}/lean-toolchain`), toolchain, id)
  const packages = lock(dir)
  assert.equal(packages.get('GameServer')?.type, 'path', id)
  assert.equal(packages.get('GameServer')?.dir, '../../lean', id)
  packages.delete('GameServer')
  const mounts = [...packages.keys()]
  for (const [name, pkg] of shared) {
    if (name === 'cslib' && id !== 'verify') continue
    if (name === 'verbose' && id !== 'proofs-verbose') continue
    assert.deepEqual(packages.get(name), pkg, `Incompatible ${name} in ${id}`)
    packages.delete(name)
  }
  assert.equal(packages.size, 0, `Unexpected dependency in ${id}: ${[...packages.keys()]}`)
  return {id, dir, mounts}
})

// Finish every lock check before invoking any game build.
mkdirSync(bindings)
for (const {id, dir, mounts} of games) {
  const target = `${dir}/.lake/packages`
  mkdirSync(`${dir}/.lake`)
  symlinkSync(`${base}/.lake/packages`, target)
  console.log(`Building ${id}`)
  execFileSync('lake', ['-q', 'build'], {cwd: dir, stdio: 'inherit'})
  assert(statSync(`${dir}/.lake/gamedata/game.json`).size > 0, id)
  unlinkSync(target)
  mkdirSync(target)
  for (const name of mounts) mkdirSync(`${target}/${name}`)
  writeFileSync(`${bindings}/${id}`, mounts.join('\n') + '\n', {flag: 'wx'})
}
