import type { ApiInventoryTile } from '@lean4game/shared/api'

import type { Checked } from './play.ts'
import { parseDocument } from './question.ts'
import { gameClient, type Workspace } from './workspace.ts'

export function available(tile: ApiInventoryTile, { progress }: Checked) {
  return (
    !tile.hidden &&
    !tile.disabled &&
    (!tile.locked ||
      progress.difficulty === 0 ||
      progress.inventory.includes(tile.name))
  )
}
export function items(checked: Checked) {
  const { data } = checked
  return (['tactic', 'theorem', 'definition'] as const).flatMap(kind =>
    data[`${kind}s`]
      .filter(tile => available(tile, checked))
      .map(tile => ({ kind, tile })),
  )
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
) {
  return [
    ...locals(checked, text, line),
    ...items(checked).map(({ kind, tile }) => {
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
