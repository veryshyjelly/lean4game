// Build-time only. Resolve all dependencies against one read-only base, then
// leave empty mount points for the subset each sandbox is allowed to see.
import assert from 'node:assert/strict'
import { games, ids } from './manifest.mjs'
import { mkdirSync, readFileSync, readdirSync, realpathSync, writeFileSync } from 'node:fs'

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
const engine = lock('/app/server/lean')
for (const [name, pkg] of engine) {
  assert.deepEqual(shared.get(name), pkg, `Incompatible ${name} in GameServer`)
}
assert.deepEqual(ids, readdirSync(root).sort())
const plans = games.map(({ id, dependencies }) => {
  const dir = `${root}/${id}`
  assert.equal(realpathSync(dir), dir)
  assert.equal(read(`${dir}/lean-toolchain`), toolchain, id)
  const packages = lock(dir)
  assert.equal(packages.get('GameServer')?.type, 'path', id)
  assert.equal(packages.get('GameServer')?.dir, '../../lean', id)
  packages.delete('GameServer')
  const mounts = [...packages.keys()]
  const required = dependencies === 'engine' ? engine : shared
  for (const [name, pkg] of required) {
    if (['cslib', 'verbose'].includes(name) && name !== dependencies) continue
    assert.deepEqual(packages.get(name), pkg, `Incompatible ${name} in ${id}`)
    packages.delete(name)
  }
  assert.equal(packages.size, 0, `Unexpected dependency in ${id}: ${[...packages.keys()]}`)
  return {id, mounts}
})

// Finish every lock check before invoking any game build.
mkdirSync(bindings)
writeFileSync('/app/server/community.json', JSON.stringify(ids) + '\n', {flag: 'wx'})
for (const {id, mounts} of plans) {
  writeFileSync(`${bindings}/${id}`, mounts.join('\n') + '\n', {flag: 'wx'})
}
