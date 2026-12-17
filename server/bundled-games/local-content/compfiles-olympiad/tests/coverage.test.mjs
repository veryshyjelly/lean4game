import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import path from 'node:path'

const checkout = process.argv[2]
assert.ok(checkout, 'Usage: coverage.test.mjs UPSTREAM_CHECKOUT')
const fixture = mkdtempSync(path.join(tmpdir(), 'compfiles-coverage-'))
try {
  mkdirSync(path.join(fixture, 'tests'))
  for (const file of ['tests/coverage.mjs', 'coverage.json', 'formulations.json', '.lake/gamedata', 'Game']) {
    cpSync(new URL(`../${file}`, import.meta.url), path.join(fixture, file), { recursive: true })
  }
  const runAudit = () => spawnSync(process.execPath, [path.join(fixture, 'tests/coverage.mjs'), checkout, '--report'], { encoding: 'utf8' })
  const baseline = runAudit()
  assert.ifError(baseline.error)
  assert.equal(baseline.status, 0, baseline.stderr)

  const reviewFile = path.join(fixture, 'formulations.json')
  const reviewId = 'Compfiles.Imo1964P1:imo1964_p1a'
  const customReview = { id: reviewId, status: 'custom', reason: 'Test review' }
  const originalReviews = readFileSync(reviewFile, 'utf8')
  const reviews = JSON.parse(originalReviews)
  const manifest = JSON.parse(readFileSync(path.join(fixture, 'coverage.json'), 'utf8'))
  const otherReviews = reviews.filter(({ id }) => id !== reviewId)
  if (!manifest.some(({ upstreamModule, declaration }) => `${upstreamModule}:${declaration}` === reviewId)) {
    for (const [records, status] of [[otherReviews, 'unreviewed'], [[...otherReviews, customReview], 'custom']]) {
      writeFileSync(reviewFile, JSON.stringify(records))
      const result = runAudit()
      assert.ifError(result.error)
      assert.equal(result.status, 0, result.stderr)
      assert.ok(result.stdout.includes(`  ${reviewId} [${status}]`), `Expected ${reviewId} to be ${status}`)
    }
  }
  for (const [record, reason] of [
    [{ id: 'Compfiles.Imo1964P1:unknown', status: 'ordinary' }, 'Unknown formulation ID'],
    [customReview, 'Duplicate formulation ID'],
    [{ id: reviewId, status: 'unreviewed' }, 'Invalid formulation status'],
    [{ id: reviewId, status: 'custom' }, 'Missing custom formulation reason'],
  ]) {
    const base = reason === 'Duplicate formulation ID' ? [...otherReviews, customReview] : otherReviews
    writeFileSync(reviewFile, JSON.stringify([...base, record]))
    const result = runAudit()
    assert.ifError(result.error)
    assert.equal(result.status, 1, result.stderr)
    assert.ok(result.stderr.includes(`${reason} ${record.id}`) ||
      result.stderr.includes(`${reason} for ${record.id}`), result.stderr)
  }
  writeFileSync(reviewFile, originalReviews)

  const target = 'Inequalities/2'
  const metadata = path.join(fixture, '.lake/gamedata/level__Inequalities__2.json')
  const level = JSON.parse(readFileSync(metadata, 'utf8'))
  for (const [label, overrides, reason] of [
    ['titled stub', { descrFormat: '', module: '[anonymous]' }, 'Missing built statement'],
    ['invalid module', { module: 'Game..Invalid' }, 'Invalid module'],
    ['missing source', { module: 'Game.Nonexistent' }, 'Missing module source'],
  ]) {
    writeFileSync(metadata, JSON.stringify({ ...level, ...overrides }))
    const result = runAudit()
    assert.ifError(result.error)
    assert.equal(result.status, 1, `${label} was not rejected: ${result.stderr}`)
    assert.ok(result.stderr.includes(`${reason} for ${target}`), result.stderr)
  }
  console.log('Coverage audit rejects invalid formulation records, titled stubs, invalid modules and missing source files')
} finally {
  rmSync(fixture, { recursive: true, force: true })
}
