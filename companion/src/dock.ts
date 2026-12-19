import { stdin, stdout } from 'node:process'
import { emitKeypressEvents, type Key } from 'node:readline'

import wrap from 'wrap-ansi'

import { coordinator, type View } from './coordinator.ts'
import { items } from './language.ts'
import { mouseInput, type Mouse } from './mouse.ts'
import { panels } from './panel.ts'
import { plain, proofView, revealHint } from './play.ts'
import { gameClient, type Workspace } from './workspace.ts'

const help = `1  Chat        h  Show hint
2  Inventory   /  Search items
3  Levels      ↵  Select level

↑ ↓   Scroll or select
n p   Next / previous level
r     Retry check
Esc   Back to chat
q     Quit`

const tacticDescriptions = new Map(
  Object.entries({
    rfl: 'Close equal expressions',
    rw: 'Rewrite using an equality',
    induction: 'Prove a base case and a step',
    exact: 'Give a proof of the goal',
    have: 'Prove an intermediate fact',
    intro: 'Introduce a hypothesis',
    apply: 'Work backwards from a theorem',
    cases: 'Split into cases',
    simp: 'Simplify the goal',
    constructor: 'Prove each part',
    assumption: 'Use a matching hypothesis',
  }),
)

export function dockState() {
  return {
    titles: new Map<string, string>(),
    tab: 1,
    scroll: 0,
    selection: 0,
    search: false,
    query: '',
    message: '',
    help: false,
    checking: false,
    detail: '',
    followSelection: true,
  }
}

/** Fit a single screen. Wrap before slicing so a long Lean diagnostic never
 * pushes the tab bar or the key legend out of view. */
export function screen(
  workspace: Workspace,
  view: View,
  state: ReturnType<typeof dockState>,
  columns: number,
  rows: number,
  color: boolean,
) {
  const width = Math.max(4, columns - 3)
  const paint = (s: string, code: string) =>
    color ? `\x1b[${code}m${s}\x1b[0m` : s
  const targets = new Map<number, number>()
  const tabs = (
    width >= 31
      ? ['Chat', 'Inventory', 'Levels']
      : width >= 20
        ? ['Chat', 'Inv', 'Lv']
        : ['', '', '']
  )
    .map((name, i) => {
      const text = `${i + 1} ${name}`.trim()
      const start = targets.size + 2
      for (
        let x = start;
        x < start + text.length + (state.tab === i + 1 ? 2 : 0) + 1;
        x++
      )
        targets.set(x, i + 1)
      return state.tab === i + 1
        ? paint(color ? ` ${text} ` : `[${text}]`, '1;94;48;5;236')
        : paint(text, '94')
    })
    .join(' ')
  const { checked } = view
  const current = workspace.files.findIndex(f => f.path === view.path)
  const proof = panels(workspace.game, view, {
    columns: width,
    color,
    compact: true,
    checking: state.checking,
  })
  let body = proof.body
  let footer = '[?] Help   [q] Quit'
  const entries =
    state.tab === 2 && checked
      ? items(checked).filter(({ tile }) =>
          tile.name.toLowerCase().includes(state.query.toLowerCase()),
        )
      : []
  const rowIndex: (number | undefined)[] = []
  let selectedLine = -1
  if (state.help) {
    body = help
    footer = '[Esc] Back'
  } else if (state.tab === 2 && state.detail) {
    body = state.detail
    footer = '[Esc] Back to inventory'
  } else if (state.tab === 3 || state.tab === 2) {
    const levels = state.tab === 3
    const lines: string[] = []
    const count = levels ? workspace.files.length : entries.length
    state.selection = Math.max(0, Math.min(state.selection, count - 1))
    // Headers and spacers have no mouse target. Wrapped descriptions and
    // statements share the target of their item, even after scrolling.
    function row(text: string, index?: number) {
      const parts = wrap(text, width, { hard: true, trim: false }).split('\n')
      lines.push(...parts)
      for (const _ of parts) rowIndex.push(index)
    }
    let lastGroup = ''
    for (let i = 0; i < count; i++) {
      const file = workspace.files[i]
      const group = levels ? file.world : entries[i].kind
      if (group !== lastGroup) {
        if (lines.length) row('')
        const title = levels ? `${group} WORLD` : `${group}S`
        row(paint(plain(title.toUpperCase()), '36'))
        row('')
        lastGroup = group
      }
      const selected = i === state.selection
      if (selected) selectedLine = lines.length
      if (levels) {
        const solved =
          checked?.progress.data[file.world]?.[file.level]?.completed
        const marker = selected ? '›' : solved ? '✓' : i === current ? '•' : '·'
        const name =
          state.titles.get(file.path) ||
          (i === current ? checked?.data.title : null) ||
          `Level ${file.level}`
        const number = String(file.level).padStart(2, '0')
        row(
          paint(
            `${marker} ${number} ${plain(name)}${selected && solved ? '  ✓' : ''}`,
            selected ? '1;94' : solved ? '32' : '94',
          ),
          i,
        )
      } else {
        const { tile, kind } = entries[i]
        const tactic = kind === 'tactic'
        const name = plain(tile.displayName || tile.name)
        const title = paint(
          `${selected ? '›' : ' '} ${name}`,
          `${selected ? '1;' : ''}${tactic ? '95' : '94'}`,
        )
        const summary = plain(tile.altTitle?.trim() || '')
        if (tactic) {
          const gloss = summary || tacticDescriptions.get(tile.name)
          row(gloss ? `${title}  ${gloss}` : title, i)
        } else {
          row(title, i)
          if (summary) row(`  ${summary}`, i)
        }
      }
    }
    body = count
      ? lines.join('\n')
      : checked
        ? 'No available items match.'
        : body
    footer = levels
      ? '[↑↓] Select  [Enter] Focus'
      : state.search
        ? `/ ${plain(state.query)}▏`
        : state.query
          ? `[/] ${plain(state.query)}   [Enter] Docs`
          : '[/] Search   [Enter] Docs'
  } else if (view.error) footer = '[r] Retry   [q] Quit'
  else if (checked && !state.checking) {
    const remaining = proofView(checked).goals[0]?.remaining
    if (checked.unsaved && remaining) footer = 'Save before revealing hints'
    else if (remaining) footer = '[h] Show hint   [?] Help'
    else if (
      checked.result.completed &&
      !checked.unsaved &&
      current < workspace.files.length - 1
    )
      footer = '[n] Next level   [?] Help'
  }
  if (state.message) footer = plain(state.message)
  const fold = (s: string) =>
    wrap(s.replaceAll('\t', '  '), width, { hard: true, trim: false }).split(
      '\n',
    )
  const header = ['', ...fold(tabs), '']
  const bottom = fold(paint(footer, '94')).slice(-2)
  // Keep the current proof independent of the active tab. If it is too tall,
  // pin the first goal and make the full context scrollable in Chat.
  const budget = Math.max(1, rows - header.length - bottom.length - 7)
  const heading = fold(proof.heading)
  const context = proof.context ? fold(proof.context) : []
  const full = [...heading, ...context]
  if (full.length <= budget) header.push(...full)
  else {
    const target = proof.target ? fold(proof.target) : []
    const preview = target.slice(0, Math.max(1, budget - 2))
    const titleRows = Math.max(0, budget - preview.length - 1)
    header.push(...heading.slice(0, titleRows), ...preview)
    if (budget > preview.length) header.push(paint('… full state in Chat', '2'))
    if (state.tab === 1 && !state.help)
      body = [proof.heading, proof.context, body].filter(Boolean).join('\n')
  }
  if (rows - header.length >= 7)
    header.push('', paint('┄'.repeat(width), '2'), '')
  const height = Math.max(1, rows - header.length - bottom.length - 2)
  const lines = selectedLine < 0 ? fold(body) : body.split('\n')
  if (selectedLine >= 0 && state.followSelection)
    state.scroll = Math.min(
      selectedLine,
      Math.max(state.scroll, selectedLine - height + 1),
    )
  state.scroll = Math.max(0, Math.min(state.scroll, lines.length - height))
  const visible = lines.slice(state.scroll, state.scroll + height)
  const more = state.scroll + height < lines.length
  const hint =
    more || state.scroll
      ? paint(`${state.scroll ? '↑' : ''}${more ? '↓' : ''}`, '2')
      : ''
  const text = [
    ...header,
    ...visible,
    ...Array(height - visible.length).fill(''),
    hint,
    ...bottom,
  ]
    .slice(0, Math.max(1, rows - 1))
    .map(line => ' ' + line)
    .join('\r\n')
  return {
    text,
    entries,
    hit(x: number, y: number) {
      if (y === 2) return { tab: targets.get(x) }
      const row = y - header.length - 1
      if (row >= 0 && row < height)
        return { item: rowIndex[state.scroll + row] }
      if (
        y === rows - 1 &&
        bottom.length === 1 &&
        x >= 2 &&
        x <= footer.length + 1 &&
        !state.message
      ) {
        if (state.help || state.detail) return { key: 'escape' }
        if (state.search) return {}
        if (state.tab === 2 && !state.search)
          return { key: x <= 13 ? '/' : 'return' }
        if (state.tab === 3) return x >= 15 ? { key: 'return' } : {}
        const action = footer.match(/^\[(.)\]/)?.[1]
        if (action)
          return {
            key:
              x >= footer.lastIndexOf('[') + 2
                ? footer[footer.lastIndexOf('[') + 1]
                : action,
          }
      }
      return {}
    },
  }
}

export async function dock(workspace: Workspace, initial?: string) {
  const state = dockState()
  let view: View = { path: initial ?? workspace.files[0].path }
  const index = () => workspace.files.findIndex(file => file.path === view.path)
  const stopped = Promise.withResolvers<void>()
  let active = false
  let frame: ReturnType<typeof screen> | undefined
  function draw() {
    if (!active) return
    frame = screen(
      workspace,
      view,
      state,
      stdout.columns,
      stdout.rows,
      !process.env.NO_COLOR,
    )
    stdout.write(
      '\x1b[H' + frame.text.replaceAll('\r\n', '\x1b[K\r\n') + '\x1b[J',
    )
  }
  const service = coordinator(workspace, next => {
    if (view.path !== next.path) {
      state.scroll = 0
      state.detail = ''
      state.selection =
        state.tab === 3
          ? workspace.files.findIndex(f => f.path === next.path)
          : 0
    }
    state.checking =
      !!view.checked && next.path === view.path && !next.checked && !next.error
    if (!state.checking) view = next
    state.message = ''
    draw()
  })
  function tab(n: number) {
    state.tab = n
    state.scroll = 0
    state.help = false
    state.search = false
    state.detail = ''
    state.followSelection = true
    state.selection = n === 3 ? index() : 0
  }
  async function focus(i: number) {
    const file = workspace.files[i]
    if (!file) return
    tab(1)
    await service.focus(file.path)
  }
  async function select(i: number) {
    if (state.tab === 3) return focus(i)
    const item = frame?.entries[i]
    if (!item || state.tab !== 2) return
    state.selection = i
    state.search = false
    const path = view.path
    const doc = await gameClient(workspace.server).getDoc(
      workspace.game,
      item.kind,
      item.tile.name,
    )
    if (view.path !== path) return
    state.detail = plain(
      [item.tile.name, doc.statement, doc.content].filter(Boolean).join('\n\n'),
    )
    state.scroll = 0
  }
  async function mouse({ button, x, y }: Mouse) {
    if (button === 64 || button === 65) {
      state.followSelection = false
      state.scroll += button === 64 ? -3 : 3
      return
    }
    if (button !== 0 || !frame) return
    const hit = frame.hit(x, y)
    state.message = ''
    if (hit.tab) tab(hit.tab)
    if (hit.item !== undefined) await select(hit.item)
    if (hit.key) await press(hit.key, { name: hit.key })
  }
  async function press(text: string, key: Key) {
    state.message = ''
    if (state.search) {
      if (key.name === 'escape') {
        state.search = false
        state.query = ''
      } else if (key.name === 'return') state.search = false
      else if (key.name === 'backspace')
        state.query = Array.from(state.query).slice(0, -1).join('')
      else if (text && !key.ctrl && !key.meta && state.query.length < 80)
        state.query += plain(text)
      state.scroll = 0
      state.selection = 0
      state.followSelection = true
    } else if (text === 'q') stopped.resolve()
    else if (text === '?') {
      state.help = !state.help
      state.scroll = 0
    } else if (key.name === 'escape' && state.detail) {
      state.detail = ''
      state.followSelection = true
      state.scroll = 0
    } else if (key.name === 'escape' && state.help) {
      state.help = false
      state.scroll = 0
    } else if (key.name === 'escape') tab(1)
    else if (/^[123]$/.test(text)) tab(Number(text))
    else if (key.name === 'tab') tab((state.tab % 3) + 1)
    else if (key.name === 'up' || key.name === 'down') {
      const change = key.name === 'up' ? -1 : 1
      if (state.tab !== 1 && !state.detail && !state.help) {
        state.followSelection = true
        state.selection += change
      } else state.scroll += change
    } else if (state.help) return
    else if (text === '/') {
      tab(2)
      state.search = true
    } else if (key.name === 'return' && state.tab !== 1 && !state.detail)
      await select(state.selection)
    else if (text === 'n' || text === 'p')
      await focus(index() + (text === 'n' ? 1 : -1))
    else if (text === 'r') await focus(index())
    else if (text === 'h' && view.checked && !state.checking) {
      if (view.checked.unsaved) state.message = 'Save before revealing hints'
      else {
        await revealHint(workspace, view.checked)
        tab(1)
        state.scroll = Infinity
      }
    }
  }
  let pending = Promise.resolve()
  function keypress(text: string, key: Key) {
    if (key.ctrl && ['c', 'd'].includes(key.name ?? ''))
      return stopped.resolve()
    queue(() => press(text, key))
  }
  function queue(action: () => Promise<void>) {
    pending = pending
      .then(action)
      .catch(e => {
        state.message = e.message
      })
      .then(draw)
  }
  const input = mouseInput(event => queue(() => mouse(event)))
  try {
    await service.start(initial)
    // Only use the server's titles for display. The trusted manifest remains
    // authoritative for which files can be focused, including older workspaces.
    void gameClient(workspace.server)
      .getGame(workspace.game)
      .then(({ worlds }) => {
        for (const file of workspace.files) {
          const title =
            worlds?.nodes[file.world]?.levels?.[file.level - 1]?.title
          if (title) state.titles.set(file.path, title)
        }
        if (state.tab === 3) draw()
      })
      .catch(() => {})
    active = true
    stdout.write('\x1b[?1049h\x1b[?25l\x1b[?1000h\x1b[?1006h')
    emitKeypressEvents(input.keys)
    input.keys.on('keypress', keypress)
    stdin.setRawMode(true).setEncoding('utf8').on('data', input.feed).resume()
    stdin.once('end', stopped.resolve)
    stdout.on('resize', draw)
    process.once('SIGTERM', stopped.resolve)
    process.once('SIGINT', stopped.resolve)
    draw()
    await stopped.promise
  } finally {
    const restore = active
    active = false
    input.close()
    stdin.off('data', input.feed).off('end', stopped.resolve).pause()
    stdin.setRawMode(false)
    stdout.off('resize', draw)
    process.off('SIGTERM', stopped.resolve)
    process.off('SIGINT', stopped.resolve)
    if (restore)
      stdout.write('\x1b[?1006l\x1b[?1000l\x1b[0m\x1b[?25h\x1b[?1049l')
    await pending
    await service.close()
  }
}
