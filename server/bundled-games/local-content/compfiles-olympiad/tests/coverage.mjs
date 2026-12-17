import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readdirSync, readFileSync, statSync } from 'node:fs'
import path from 'node:path'

const revision = 'd5377252e05b2a66b3d79974987dbe04e153f588'
const [checkout, report] = process.argv.slice(2)
assert.ok(checkout && (report === '--strict' || report === '--report'),
  'Usage: coverage.mjs UPSTREAM_CHECKOUT --report|--strict')
const git = (...args) => execFileSync('git', ['-C', checkout, ...args], { encoding: 'utf8' })
assert.equal(git('rev-parse', 'HEAD').trim(), revision)
assert.equal(git('status', '--porcelain', '--untracked-files=no'), '', 'Modified upstream source')

const extractedDir = path.join(checkout, '_extracted/problems')
const manifest = JSON.parse(readFileSync(new URL('../coverage.json', import.meta.url), 'utf8'))
const gameDir = new URL('../', import.meta.url)
const gameData = new URL('.lake/gamedata/', gameDir)
const json = filename => JSON.parse(readFileSync(new URL(filename, gameData), 'utf8'))

// The pinned trees use single-line command heads. Ignore strings and nested Lean
// comments before matching them, keeping the extractor's determine marker.
function commandText(text, extracted) {
  const tokens = /"(?:\\[\s\S]|[^"\\])*"|--[^\n]*|\/-|-\//g
  const blank = chunk => chunk.replace(/[^\n]/g, ' ')
  let result = ''
  let end = 0
  for (let token; (token = tokens.exec(text));) {
    result += text.slice(end, token.index)
    if (token[0] === '/-') {
      const delimiters = /\/-|-\//g
      delimiters.lastIndex = tokens.lastIndex
      for (let depth = 1; depth;) {
        const delimiter = delimiters.exec(text)
        assert.ok(delimiter, 'Unclosed Lean block comment')
        depth += delimiter[0] === '/-' ? 1 : -1
      }
      const comment = text.slice(token.index, delimiters.lastIndex)
      result += extracted && comment === '/- determine -/' ? 'determine_marker' : blank(comment)
      tokens.lastIndex = delimiters.lastIndex
    } else {
      result += blank(token[0])
    }
    end = tokens.lastIndex
  }
  return result + text.slice(end)
}

const modifiers = '(?:(?:public|private|protected|noncomputable|unsafe|partial)[ \\t]+)*'
function names(text, command) {
  return [...text.matchAll(new RegExp(`^[ \\t]*${modifiers}(?:${command})[ \\t]+([^\\s(:{\\[]+)`, 'gm'))]
    .map(match => match[1])
}

function unique(values, label) {
  const set = new Set(values)
  assert.equal(set.size, values.length, `Duplicate ${label}: ${values.filter((v, i) => values.indexOf(v) !== i)}`)
  return set
}

const sourceFiles = git('ls-files', '-z', '--', 'Compfiles/').split('\0').filter(f => f.endsWith('.lean'))
const expectedFiles = new Set()
const upstream = new Map()
let determineCount = 0
for (const file of sourceFiles) {
  const source = commandText(readFileSync(path.join(checkout, file), 'utf8'), false)
  const problems = names(source, 'problem')
  const determines = names(source, 'determine')
  if (!problems.length && !determines.length) continue
  const relative = file.slice('Compfiles/'.length)
  expectedFiles.add(relative)
  const extracted = commandText(readFileSync(path.join(extractedDir, relative), 'utf8'), true)
  const upstreamModule = file.slice(0, -5).replaceAll('/', '.')
  // Any other surviving theorem comes from an ordinary source theorem, not a `problem`.
  const ordinary = new Set(names(source, 'theorem'))
  const extractedProblems = names(extracted, 'theorem').filter(name => !ordinary.has(name) || problems.includes(name))
  assert.deepEqual(extractedProblems.sort(), problems.sort(), `${file}: extracted problem IDs differ from source`)
  assert.deepEqual(names(extracted, 'determine_marker[ \\t]+abbrev').sort(), determines.sort(),
    `${file}: extracted determine IDs differ from source`)
  determineCount += determines.length
  for (const declaration of unique(problems, `${upstreamModule} problem IDs`)) {
    upstream.set(`${upstreamModule}:${declaration}`, upstreamModule)
  }
}
assert.deepEqual(readdirSync(extractedDir, { recursive: true }).filter(f => f.endsWith('.lean')).sort(),
  [...expectedFiles].sort(), 'Extracted module set differs from candidate source modules')

const reviews = JSON.parse(readFileSync(new URL('formulations.json', gameDir), 'utf8'))
const reviewed = new Map()
for (const { id, status, reason } of reviews) {
  assert.ok(upstream.has(id), `Unknown formulation ID ${id}`)
  assert.ok(!reviewed.has(id), `Duplicate formulation ID ${id}`)
  assert.ok(status === 'ordinary' || status === 'custom', `Invalid formulation status for ${id}`)
  assert.ok(status !== 'custom' || (typeof reason === 'string' && reason.trim()),
    `Missing custom formulation reason for ${id}`)
  reviewed.set(id, { status, reason })
}

const address = (world, level) => `${world}/${level}`
const warmups = new Set(['Inequalities/1', 'NumberTheory/1'])
const worlds = json('game.json').worlds.nodes
const levels = new Set(Object.entries(worlds).flatMap(([world, { levels }]) =>
  levels.map((_, index) => address(world, index + 1))))
for (const warmup of warmups) assert.ok(levels.has(warmup), `Missing pilot warm-up ${warmup}`)
const mapped = new Set()
const mappedLevels = new Set()
for (const { upstreamModule, declaration, world, level } of manifest) {
  const id = `${upstreamModule}:${declaration}`
  const target = address(world, level)
  assert.ok(upstream.has(id), `Unknown upstream ID ${id}`)
  assert.ok(!mapped.has(id), `Duplicate upstream ID ${id}`)
  assert.ok(Number.isSafeInteger(level) && levels.has(target) && !warmups.has(target), `Invalid challenge target ${target}`)
  assert.ok(!mappedLevels.has(target), `Reused challenge target ${target}`)
  const { title, descrFormat, module } = json(`level__${world}__${level}.json`)
  assert.ok(title, `Missing title for ${target}`)
  assert.ok(typeof descrFormat === 'string' && descrFormat.trim(), `Missing built statement for ${target}`)
  assert.ok(typeof module === 'string' && module !== '[anonymous]' &&
    module.split('.').every(part => part && !/[\s/\\%?#:\[\]]/.test(part)), `Invalid module for ${target}: ${module}`)
  const source = new URL(`${module.replaceAll('.', '/')}.lean`, gameDir)
  assert.ok(statSync(source, { throwIfNoEntry: false })?.isFile(), `Missing module source for ${target}: ${module}`)
  mapped.add(id)
  mappedLevels.add(target)
}
for (const level of levels) {
  assert.ok(warmups.has(level) || mappedLevels.has(level), `Untracked challenge level ${level}`)
}

const missing = [...upstream.keys()].filter(id => !mapped.has(id)).sort()
console.log(`${expectedFiles.size} candidate modules; ${upstream.size} upstream problems; ${determineCount} determine declarations (not separately counted).`)
console.log(`${mapped.size} mapped challenges; ${warmups.size} excluded warm-ups; ${missing.length} missing.`)
const batches = new Map()
const missingByStatus = { ordinary: 0, custom: 0, unreviewed: 0 }
for (const id of missing) {
  const { status, reason } = reviewed.get(id) ?? { status: 'unreviewed' }
  missingByStatus[status]++
  const batch = upstream.get(id).split('.').at(-1).match(/^\D+/)?.[0] ?? 'Other'
  const entries = batches.get(batch) ?? []
  entries.push(`  ${id} [${status}]${reason ? ` ${reason}` : ''}`)
  batches.set(batch, entries)
}
console.log(`Missing by formulation: ${missingByStatus.ordinary} reviewed ordinary; ${missingByStatus.custom} confirmed custom; ${missingByStatus.unreviewed} unreviewed.`)
for (const [batch, entries] of batches) console.log(`${batch}: ${entries.length} missing\n${entries.join('\n')}`)
if (missing.length && report !== '--report') process.exitCode = 1
