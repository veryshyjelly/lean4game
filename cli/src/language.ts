import type { ApiInventoryTile } from '@lean4game/shared/api'

import type { Checked } from './play.ts'
import { parseDocument } from './question.ts'
import { gameClient, type Workspace } from './workspace.ts'

function permitted(tile: ApiInventoryTile, { progress }: Checked) {
  return (
    !tile.disabled &&
    (!tile.locked ||
      progress.difficulty === 0 ||
      progress.inventory.includes(tile.name))
  )
}

export function available(tile: ApiInventoryTile, checked: Checked) {
  return !tile.hidden && permitted(tile, checked)
}

export function items(checked: Checked, mode: 'visible' | 'completion' = 'visible') {
  const { data } = checked
  return (['tactic', 'theorem', 'definition'] as const).flatMap(kind =>
    data[`${kind}s`]
      .filter(tile =>
        mode === 'completion' && kind === 'tactic'
          ? permitted(tile, checked)
          : available(tile, checked),
      )
      .map(tile => ({ kind, tile })),
  )
}

// Anonymous examples carry no namespace. Only infer one if the available
// theorems agree. Use the full inventory, not the current search results.
function levelNamespace(checked: Checked, inventory: ReturnType<typeof items>) {
  const prefix = (name: string) => name.slice(0, name.lastIndexOf('.') + 1)
  const statement = checked.data.statementName ?? ''
  if (statement !== '[anonymous]') return prefix(statement)
  const namespaces = new Set(
    inventory
      .filter(item => item.kind === 'theorem')
      .map(({ tile }) => prefix(tile.name)),
  )
  return namespaces.size === 1 ? [...namespaces][0] : ''
}

/** Shorten direct members only, leaving lookup keys and proof source untouched. */
export function statementFormatter(checked: Checked) {
  const inventory = items(checked)
  const namespace = levelNamespace(checked, inventory)
  const reserved = new Set<string>()
  for (const { tile } of inventory) {
    const short = tile.name.slice(tile.name.lastIndexOf('.') + 1)
    if (tile.name !== namespace + short) reserved.add(short)
  }
  return (statement: string) => {
    if (!namespace) return statement
    const names = /"(?:\\.|[^"\\])*"|«[^»]*»|[\p{L}\p{M}\p{N}_'!?]+(?:\.[\p{L}\p{M}\p{N}_'!?]+)+/gu
    const tokens = statement.match(names) ?? []
    const conflicts = new Set(reserved)
    for (const token of tokens) {
      const short = token.slice(token.lastIndexOf('.') + 1)
      if (token !== namespace + short) conflicts.add(short)
    }
    return statement.replace(names, token => {
      const short = token.slice(namespace.length)
      return token.startsWith(namespace) && !short.includes('.') && !conflicts.has(short)
        ? short
        : token
    })
  }
}

// Use only fully preceding steps that still match the checked text while typing.
function locals(checked: Checked, text: string, line: number) {
  const prefix = parseDocument(text.split('\n').slice(0, line).join('\n')).steps
  let i = 0
  while (
    i < prefix.length &&
    prefix[i] === checked.proof.steps[i] &&
    checked.result.steps[i + 1]
  )
    i++
  return (
    checked.result.steps[i]?.goals[0]?.hyps.flatMap(h =>
      h.names.map(label => ({ label, kind: 6, detail: h.type })),
    ) ?? []
  )
}
function snippet(template: string) {
  let index = 0
  return template.replace(/\$[$_,+;]?|[\\}]/g, token => {
    if (token === '$$' || token === '$') return '\\$'
    if (token.startsWith('$')) return `$${++index}`
    return `\\${token}`
  })
}
export function completions(
  checked: Checked,
  text: string,
  line: number,
  snippets: boolean,
  character?: number,
) {
  const hypotheses = locals(checked, text, line)
  const inventory = items(checked, 'completion')
  const before = (text.split('\n')[line] ?? '').slice(0, character)
  const qualifier = before.match(/([\p{L}\p{M}\p{N}_'.!?]+\.)[\p{L}\p{M}\p{N}_'!?]*$/u)?.[1]
  if (qualifier) {
    // Zed replaces only the identifier after the dot. Never duplicate the prefix.
    return inventory.flatMap(({ kind, tile }) => {
      if (kind === 'tactic' || !tile.name.startsWith(qualifier)) return []
      const suffix = tile.name.slice(qualifier.length)
      return [{ label: suffix, insertText: suffix, kind: 3, detail: tile.name }]
    })
  }

  const namespace = levelNamespace(checked, inventory)
  const counts = new Map<string, number>()
  for (const { tile } of inventory) {
    const short = tile.name.slice(tile.name.lastIndexOf('.') + 1)
    counts.set(short, (counts.get(short) ?? 0) + 1)
  }
  const aliases = new Map<string, string>()
  for (const { kind, tile } of inventory) {
    const name = tile.displayName
    if (
      kind === 'tactic' || tile.insert != null || !namespace ||
      !/^[\p{L}_][\p{L}\p{M}\p{N}_'!?]*$/u.test(name) ||
      tile.name !== namespace + name || counts.get(name) !== 1 ||
      hypotheses.some(h => h.label === name)
    ) continue
    aliases.set(tile.name, name)
  }
  return [
    ...hypotheses,
    ...Array.from(aliases, ([detail, label]) => ({ label, insertText: label, kind: 3, detail })),
    // Don't let editor ranking pick a duplicate qualified insertion.
    ...inventory.filter(({ tile }) => !aliases.has(tile.name)).map(({ kind, tile }) => {
      const tactic = kind === 'tactic'
      const base = {
        label: tile.name,
        kind: tactic ? 14 : 3,
        detail: tile.altTitle || kind,
      }
      if (tactic && tile.insert && snippets)
        return {
          ...base,
          insertText: snippet(tile.insert),
          insertTextFormat: 2,
        }
      return {
        ...base,
        insertText: tactic ? tile.name : (tile.insert ?? tile.name),
      }
    }),
  ]
}

export async function hover(
  workspace: Workspace,
  checked: Checked,
  text: string,
  line: number,
  character: number,
) {
  const source = text.split('\n')[line] ?? ''
  const word = Array.from(source.matchAll(/[\p{L}\p{M}\p{N}_'.!?]+/gu)).find(
    m => m.index <= character && m.index + m[0].length >= character,
  )?.[0]
  if (!word) return null
  const local = locals(checked, text, line).find(h => h.label === word)
  if (local)
    return {
      contents: { kind: 'plaintext', value: `${word} : ${local.detail}` },
    }
  const item = items(checked).find(
    ({ tile }) => tile.name === word || tile.displayName === word,
  )
  if (!item) return null
  const doc = await gameClient(workspace.server).getDoc(
    workspace.game,
    item.kind,
    item.tile.name,
  )
  return {
    contents: {
      kind: 'plaintext',
      value: [doc.statement, doc.content].filter(Boolean).join('\n\n'),
    },
  }
}
