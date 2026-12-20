import type { RootContent } from 'mdast'
import { fromMarkdown } from 'mdast-util-from-markdown'
import wrap from 'wrap-ansi'

import { plain } from './play.ts'
import { leanSymbol } from './symbols.ts'

// Translate only known TeX commands in math spans, not arbitrary Lean aliases.
const operators = new Map(Object.entries({
  times: '×', cdot: '·', div: '÷', pm: '±',
  le: '≤', leq: '≤', ge: '≥', geq: '≥', ne: '≠', neq: '≠',
  in: '∈', notin: '∉', subset: '⊂', subseteq: '⊆', cup: '∪', cap: '∩',
  to: '→', rightarrow: '→', Rightarrow: '⇒', iff: '↔', leftrightarrow: '↔',
  implies: '⇒', impliedby: '⇐', Leftarrow: '⇐', Leftrightarrow: '⇔',
  Longrightarrow: '⇒', Longleftarrow: '⇐', Longleftrightarrow: '⇔',
  land: '∧', lor: '∨', mid: '∣', equiv: '≡',
}))

// TeX commands and Lean input shortcuts overlap but aren't interchangeable:
// for example, Lean's `\frac` inserts ¼ rather than taking two arguments.
const mathNames = new Set(`N Z Q R C nat int real forall exists neg not lambda
  alpha beta gamma delta epsilon varepsilon zeta eta theta vartheta iota kappa
  mu nu xi pi rho sigma tau upsilon phi varphi chi psi omega Gamma Delta Theta
  Lambda Xi Pi Sigma Upsilon Phi Psi Omega sum prod infty emptyset top bot`.split(/\s+/))

function inlineMath(math: string) {
  return math
    .replace(/\\operatorname\{([a-zA-Z]+)\}/g, '$1')
    .replace(/\\mathbb\{([NZQRC])\}/g, (raw, name: string) => leanSymbol(name) ?? raw)
    .replace(/\\([a-zA-Z]+)/g, (raw, name: string) => {
      if (mathNames.has(name)) return leanSymbol(name) ?? raw
      if (name === 'dvd' || name === 'and' || name === 'or') {
        const op = leanSymbol(name)
        return op ? ` ${op} ` : raw
      }
      const symbol = operators.get(name)
      return symbol ? ` ${symbol} ` : raw
    })
    .replace(/(?<![<>=!:])=(?![=>])/g, ' = ')
    .replace(/ +/g, ' ')
    .trim()
}

/** Render authored prose only. Never interpret Lean statements as Markdown.
 * Sanitize after parsing too: character references can decode to terminal controls. */
export function markdown(source: string, width: number, color = false) {
  const style = (text: string, code: string) =>
    color ? `\x1b[${code}m${text}\x1b[0m` : text
  function block(node: RootContent, columns: number): string {
    const children = (separator = '') =>
      'children' in node
        ? node.children.map(child => block(child, columns)).join(separator)
        : ''
    function indent(prefix: string, continuation: string) {
      const inner = Math.max(4, columns - prefix.length)
      const text =
        'children' in node
          ? node.children.map(child => block(child, inner)).join('\n\n')
          : ''
      return (
        prefix +
        wrap(text, inner, { hard: true, trim: false }).replaceAll(
          '\n',
          '\n' + continuation,
        )
      )
    }
    switch (node.type) {
      case 'paragraph':
        // A space after a full row belongs to neither line. Keep indentation
        // handling for code blocks, list markers and quotes separate.
        return wrap(children(), columns, { hard: true, trim: true })
      case 'text':
        return plain(node.value)
          .replace(
            /(?<!\$)\$([^\s$](?:[^$\n]*[^\s$])?)\$(?!\$)/g,
            (_, math: string) => style(inlineMath(math), '33'),
          )
          .replace(/\n\s*/g, ' ')
      case 'break':
        return '\n'
      case 'heading':
        return style(children(), '1;36')
      case 'strong':
        return style(children(), '1')
      case 'emphasis':
        return style(children(), '3')
      case 'inlineCode':
        return style(plain(node.value), '95')
      case 'code':
        return style(
          plain(node.value)
            .split('\n')
            .map(line => '  ' + line)
            .join('\n'),
          '95',
        )
      case 'link':
        return style(children(), '4;94')
      case 'image':
        return plain(node.alt ?? '')
      case 'blockquote':
        return indent('│ ', '│ ')
      case 'thematicBreak':
        return '┄'.repeat(columns)
      case 'list':
        return node.children
          .map((item, i) => {
            const marker = node.ordered ? `${(node.start ?? 1) + i}. ` : '• '
            const pad = ' '.repeat(marker.length)
            const body = block(item, Math.max(4, columns - marker.length))
            return marker + body.replaceAll('\n', '\n' + pad)
          })
          .join(node.spread ? '\n\n' : '\n')
      case 'listItem':
        return wrap(children('\n'), columns, { hard: true, trim: false })
      case 'html':
        return /^<br\s*\/?>$/i.test(node.value) ? '\n' : plain(node.value)
      default:
        return children()
    }
  }
  return fromMarkdown(source)
    .children.map(node => block(node, width))
    .filter(Boolean)
    .join('\n\n')
}

// The surrounding panel supplies the color and wraps the whole heading.
export function levelTitle(title: string) {
  return markdown(title, Math.max(4, title.length * 4)).replace(/\s+/g, ' ').trim()
}
