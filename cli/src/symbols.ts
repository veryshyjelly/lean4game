import { AbbreviationProvider } from '@leanprover/unicode-input'

const symbols = new AbbreviationProvider({
  abbreviationCharacter: '\\',
  customTranslations: {},
  eagerReplacementEnabled: true,
}).getSymbolsByAbbreviation()
/** Exact input only; never insert editor snippet placeholders in prose. */
export function leanSymbol(alias: string) {
  if (!Object.hasOwn(symbols, alias)) return undefined
  const value = symbols[alias]
  return value.includes('$CURSOR') ? undefined : value
}

const aliases = Object.keys(symbols).sort((a, b) => a.length - b.length)
const limit = 40

/** Local Lean input, independent of server checks and inventory restrictions. */
export function symbolCompletions(
  text: string,
  position: { line: number; character: number },
  snippets: boolean,
) {
  const { line, character } = position
  const source = text.split('\n')[line]
  if (source === undefined || character > source.length) return
  // JS string offsets and LSP positions both count UTF-16 code units.
  const before = source.slice(0, character)
  let start = before.lastIndexOf('\\')
  if (start < 0) return
  if (before[start - 1] === '\\') start--
  const typed = before.slice(start + 1)
  if (/\s/.test(typed) && typed !== '+ ') return
  const range = { start: { line, character: start }, end: position }
  const items = []
  for (const alias of aliases) {
    if (!alias.startsWith(typed)) continue
    const symbol = symbols[alias]
    const paired = snippets && symbol.includes('$CURSOR')
    const visible = symbol.replace('$CURSOR', '')
    const newText = paired
      ? symbol.split('$CURSOR').map(s => s.replace(/[\\$}]/g, '\\$&')).join('$0')
      : visible
    const input = `\\${alias}`
    items.push({
      label: `${input}  ${visible}`,
      filterText: input,
      sortText: String(items.length).padStart(2, '0'),
      kind: 12,
      insertTextFormat: paired ? 2 : 1,
      textEdit: { range, newText },
    })
    if (items.length === limit) break
  }
  // Re-query on each keystroke: the initial list is intentionally bounded.
  return items.length ? { isIncomplete: true, items } : undefined
}
