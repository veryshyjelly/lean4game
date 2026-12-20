import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

import { Language, Parser, Query } from 'web-tree-sitter'

const read = path => readFileSync(path, 'utf8')
const config = read('languages/leangame/config.toml')
assert.match(config, /^path_suffixes = \["leangame"\]$/m)
assert.match(config, /^grammar = "leangame"$/m)
await Parser.init()
const language = await Language.load('leangame.wasm')
const parser = new Parser()
parser.setLanguage(language)
const query = new Query(language, read('languages/leangame/highlights.scm'))
function tokens(source) {
  const tree = parser.parse(source)
  assert.equal(tree.rootNode.hasError, false, tree.rootNode.toString())
  return query
    .captures(tree.rootNode)
    .map(({ name, node }) => [name, node.text])
}
assert.deepEqual(tokens('rw [g]\nrw [h] -- done'), [
  ['function', 'rw'],
  ['punctuation.bracket', '['],
  ['punctuation.bracket', ']'],
  ['function', 'rw'],
  ['punctuation.bracket', '['],
  ['punctuation.bracket', ']'],
  ['comment', '-- done'],
])
assert.deepEqual(
  tokens('intro α\nhave h₁ := by\n  exact α\nsimp [← h₁] at *')
    .filter(([name]) => name === 'function')
    .map(([, text]) => text),
  ['intro', 'exact', 'simp'],
)
assert.deepEqual(
  tokens('induction b\nrepeat rw [add_zero]\nnth_rewrite 2 [two_eq_succ_one]\nnth_rw 1 [h]')
    .filter(([name]) => name === 'function')
    .map(([, text]) => text),
  ['induction', 'repeat', 'rw', 'nth_rewrite', 'nth_rw'],
)
assert.deepEqual(tokens('repeat_count -- repeat'), [['comment', '-- repeat']])
assert.deepEqual(tokens('/- rw -/\nexact "simp"'), [
  ['comment', '/- rw -/'],
  ['function', 'exact'],
  ['string', '"simp"'],
])
assert.deepEqual(tokens('rw [← Nat.add_comm,').slice(0, 3), [
  ['function', 'rw'],
  ['punctuation.bracket', '['],
  ['operator', '←'],
])
console.log(
  'Standalone tactics, Unicode, comments, incomplete edits and file isolation passed',
)

const tasks = JSON.parse(read('languages/leangame/tasks.json'))
const keymap = JSON.parse(read('vim-keymap.json'))
assert.equal(keymap.context, 'Editor && vim_mode == normal && extension == leangame')
const labels = Object.values(keymap.bindings).map(([action, args]) => {
  assert.equal(action, 'task::Spawn')
  return args.task_name
})
assert.deepEqual(labels.sort(), tasks.map(task => task.label).sort())
for (const task of tasks) {
  assert.equal(task.command, `lean4game send ${task.label.split(': ')[1]}`)
  assert.equal(task.cwd, '$ZED_DIRNAME')
  assert.equal(task.save, 'none')
  assert.equal(task.reveal, 'never')
  assert.equal(task.hide, 'always')
}
