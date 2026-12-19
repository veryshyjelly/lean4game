// Opt-in acceptance against a running game server. Use a disposable Docker filesystem.
import assert from 'node:assert/strict'
import { appendFile, readdir } from 'node:fs/promises'

import { navigation } from '@lean4game/shared/navigation'

import { screen, dockState } from '../src/dock.ts'
import { checkFile } from '../src/play.ts'
import { openWorkspace, materialize, gameClient } from '../src/workspace.ts'
const server = process.argv[2]
const root = '/tmp/nng-test'
const workspace = await openWorkspace(root, server, 'leanprover-community/nng4')
const first = workspace.files.find(f => f.world === 'Tutorial' && f.level === 1)
assert.deepEqual(await readdir(root), ['.lean4game', 'Tutorial'])
assert.equal((await readdir(root + '/Tutorial')).length, 1)
console.log(workspace.files.length, 'levels;', first.path)
await appendFile(root + '/' + first.path, 'rfl\n')
const checked = await checkFile(workspace, first.path)
assert.ok(checked.result.completed)
const doc = await gameClient(server).getDoc(workspace.game, 'tactic', 'rfl')
const inventory = screen(
  workspace,
  { path: first.path, checked },
  { ...dockState(), tab: 2, detail: doc },
  52,
  45,
  false,
)
assert.match(inventory.text, /Summary[\s\S]*Example/)
assert.doesNotMatch(inventory.text, /##|`|\(lean docstring\)|\$0\+x\$/)
console.log(inventory.text.trim())
const frame = screen(
  workspace,
  { path: first.path, checked },
  { ...dockState(), tab: 3 },
  74,
  40,
  false,
)
console.log(frame.text.trim())
assert.ok(frame.diagram.full)
assert.match(frame.text, /Multiplication.*Implication/)
assert.equal(frame.next[0].level, 2)
await materialize(workspace, frame.next[0].path)
assert.equal((await readdir(root + '/Tutorial')).length, 2)
// Exercise the fork with simulated later progress, not a claim of further Lean solves.
const progress = structuredClone(checked.progress)
for (const file of workspace.files.filter(f =>
  ['Tutorial', 'Addition'].includes(f.world),
)) {
  progress.data[file.world] ??= {}
  progress.data[file.world][file.level] = { completed: true }
}
const graph = navigation(workspace.files, workspace.edges, progress)
const addition = graph.worlds.find(w => w.id === 'Addition')
assert.deepEqual(
  graph
    .successors(addition.levels.at(-1))
    .map(f => f.world)
    .sort(),
  ['Implication', 'Multiplication'],
)
console.log(
  'NNG Tutorial/1 checked; lazy next and simulated Addition fork passed',
)
