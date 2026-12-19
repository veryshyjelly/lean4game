import type { ApiLevelData } from '@lean4game/shared/api'
import { parseProof } from '@lean4game/shared/proof'

import type { LevelFile } from './workspace.ts'

const marker = '-- Level '

/** The server supplies the statement, not a proof template or solution. */
export function question(file: LevelFile, data: ApiLevelData) {
  const title = data.title?.trim()
  const statement = data.descrFormat?.trim()
  const description =
    data.descrText?.trim() || (!statement && data.introduction?.trim())
  const heading = `Level ${file.level} · ${file.world}${title ? ` — ${title}` : ''}`
  const parts = [heading, description, statement].filter(Boolean)
  const header = parts
    .join('\n\n')
    .split(/\r\n?|\n|\u2028|\u2029/)
    .map(line => {
      const clean = line
        .replace(/[\p{Cc}\u202a-\u202e\u2066-\u2069]/gu, ' ')
        .trimEnd()
      return clean ? `-- ${clean}` : '--'
    })
    .join('\n')
  // Leave room for tactics even if an author supplies a very long introduction.
  return Buffer.byteLength(header) > 16384
    ? `${marker}${file.level}\n\n`
    : `${header}\n\n`
}

export function hasQuestion(text: string) {
  return text.startsWith(marker)
}

/** Blank leading comment lines rather than deleting them: Lean's proof-relative
 * offsets must still map to the same physical lines in the editor. */
export function parseDocument(text: string) {
  const lines = text.split('\n')
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i].trimStart()
    if (line && !line.startsWith('--')) break
    lines[i] = ''
  }
  return parseProof(lines.join('\n'))
}
