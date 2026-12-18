/** Prefix added to each proof line in the generated Lean document. */
export const runnerIndent = '  '

/** Parse Raw editor text or a legacy save. Typewriter already supplies steps. */
export function parseProof(code: string) {
  const steps: string[] = []
  const lines: { line: number; removed: number; length: number }[] = []
  let base: number | undefined
  for (const [line, raw] of code.split('\n').entries()) {
    if (!raw.trim()) continue
    const indent = raw.length - raw.trimStart().length
    base ??= indent
    const removed = Math.min(indent, base)
    const text = raw.slice(removed).trimEnd()
    lines.push({ line, removed, length: text.length })
    if (indent > base) steps[steps.length - 1] += '\n' + text
    else steps.push(text)
  }

  // Lean already reports proof-relative lines. Columns are UTF-16 offsets
  // in the generated document, including the Runner indentation.
  function sourcePosition(line: number, character: number) {
    const source = lines[line]
    if (!source) return undefined
    const offset = Math.max(0, character - runnerIndent.length)
    return {
      line: source.line,
      character: source.removed + Math.min(offset, source.length),
    }
  }
  return { steps, sourcePosition }
}
