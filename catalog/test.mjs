// Exercise onboarding without building an image or modifying the checkout.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { existsSync, copyFileSync, mkdirSync, readFileSync, unlinkSync, writeFileSync } from 'node:fs'
import { games } from './manifest.mjs'

const read = path => readFileSync(path, 'utf8')
const root = process.cwd()
process.chdir('/tmp')
mkdirSync('catalog')
for (const file of ['Dockerfile', 'catalog/README.md', 'catalog/aliases.json', 'catalog/paths.json', 'catalog/manifest.mjs', 'catalog/sync.mjs']) {
  copyFileSync(`${root}/${file}`, file)
}
const extra = { id: 'sample', source: 'example/game', revision: '1'.repeat(40), license: 'MIT', dependencies: 'engine' }
const rows = [...games, extra].sort((a, b) => a.id < b.id ? -1 : 1)
for (const { id } of rows) {
  mkdirSync(`games/${id}`, { recursive: true })
  if (existsSync(`${root}/games/${id}/NOTICE`)) writeFileSync(`games/${id}/NOTICE`, 'fixture')
  for (const file of ['LICENSE', 'Game.lean', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']) {
    writeFileSync(`games/${id}/${file}`, 'fixture')
  }
}
function run(entries, check, success) {
  writeFileSync('catalog/games.json', JSON.stringify(entries))
  const args = ['catalog/sync.mjs']
  if (check) args.push('--check')
  const result = spawnSync(process.execPath, args, { encoding: 'utf8' })
  assert.equal(result.status, success ? 0 : 1, result.stderr)
}
run(games, false, false) // unlisted directory
run(rows, true, false) // generated files still refer to the old game set
run(rows, false, true)
const after = read('/out/Dockerfile')
assert(after.includes('FROM game AS game-sample\n') && after.includes('--from=game-sample '))
for (const block of read('Dockerfile').matchAll(/FROM game AS game-.*\n(?:COPY .*\n){2}RUN .*\n/g)) {
  assert(after.includes(block[0]), `Existing build stage changed: ${block[0]}`)
}
copyFileSync('/out/Dockerfile', 'Dockerfile')
copyFileSync('/out/README.md', 'catalog/README.md')
run(rows, true, true)
run([...rows, extra], false, false)
for (const invalid of [{ revision: 'main' }, { dependencies: 'all' }, { smoke: { world: 'Demo', tactics: [] } }]) {
  run(rows.map(game => game === extra ? { ...game, ...invalid } : game), false, false)
}
const paths = JSON.parse(read('catalog/paths.json'))
const link = [games[0].id, 'sample']
for (const edge of [['sample', 'missing'], ['sample', 'sample'], link, [...link].reverse(), ['sample']]) {
  writeFileSync('catalog/paths.json', JSON.stringify([...paths, link, edge]))
  run(rows, true, false)
}
writeFileSync('catalog/paths.json', JSON.stringify([...paths, link]))
run(rows, true, true)
unlinkSync('games/sample/LICENSE')
run(rows, false, false)
console.log('Catalog onboarding and rejection checks passed')
