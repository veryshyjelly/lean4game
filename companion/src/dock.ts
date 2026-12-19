import { stdin, stdout } from 'node:process'
import { emitKeypressEvents, type Key } from 'node:readline'

import wrap from 'wrap-ansi'

import { coordinator, type View } from './coordinator.ts'
import { inventory, render } from './panel.ts'
import { plain, proofView, revealHint } from './play.ts'
import type { Workspace } from './workspace.ts'

const help = `1  Chat        h  Show hint
2  Inventory   /  Search items
3  Levels      ↵  Select level

↑ ↓   Scroll or select
n p   Next / previous level
r     Retry check
Esc   Back to chat
q     Quit`

export function dockState() {
  return {
    tab: 1,
    scroll: 0,
    selection: 0,
    search: false,
    query: '',
    message: '',
    help: false,
    checking: false,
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
  const tabs = (
    width >= 30 ? ['Chat', 'Inventory', 'Levels'] : ['Chat', 'Inv', 'Lv']
  )
    .map((name, i) => {
      const text = `${i + 1} ${name}`
      return state.tab === i + 1
        ? paint(color ? ` ${text} ` : `[${text}]`, '1;94;48;5;236')
        : paint(text, '94')
    })
    .join(' ')
  const { checked } = view
  const current = workspace.files.findIndex(f => f.path === view.path)
  let body = render(workspace.game, view, {
    columns: width,
    color,
    compact: true,
    checking: state.checking,
  })
  let footer = '[?] Help   [q] Quit'
  let selectedLine = -1
  if (state.help) {
    body = help
    footer = '[Esc] Back'
  } else if (state.tab === 3) {
    const lines: string[] = []
    for (const [i, file] of workspace.files.entries()) {
      if (i === state.selection) selectedLine = lines.length
      const solved = checked?.progress.data[file.world]?.[file.level]?.completed
      const text = `${i === state.selection ? '›' : ' '} ${solved ? '✓' : '·'} ${plain(file.world)} / ${String(file.level).padStart(2, '0')}`
      lines.push(
        ...wrap(
          paint(
            text,
            i === state.selection ? '1;94' : i === current ? '36' : '2',
          ),
          width,
          { hard: true, trim: false },
        ).split('\n'),
      )
    }
    body = lines.join('\n')
    footer = '[↑↓] Select  [Enter] Focus'
  } else if (state.tab === 2) {
    if (checked)
      body = plain(inventory(checked, state.query)).replaceAll('\n', '\n\n')
    footer = state.search
      ? `/ ${plain(state.query)}▏`
      : '[/] Search   [Esc] Back'
    if (state.query && !state.search)
      body = `/ ${plain(state.query)}\n\n${body}`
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
  const height = Math.max(1, rows - header.length - bottom.length - 2)
  const lines = selectedLine < 0 ? fold(body) : body.split('\n')
  if (selectedLine >= 0)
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
  return [
    ...header,
    ...visible,
    ...Array(height - visible.length).fill(''),
    hint,
    ...bottom,
  ]
    .slice(0, Math.max(1, rows - 1))
    .map(line => ' ' + line)
    .join('\r\n')
}

export async function dock(workspace: Workspace, initial?: string) {
  const state = dockState()
  let view: View = { path: initial ?? workspace.files[0].path }
  const index = () => workspace.files.findIndex(file => file.path === view.path)
  const stopped = Promise.withResolvers<void>()
  let active = false
  function draw() {
    if (!active) return
    const frame = screen(
      workspace,
      view,
      state,
      stdout.columns,
      stdout.rows,
      !process.env.NO_COLOR,
    )
    stdout.write('\x1b[H' + frame.replaceAll('\r\n', '\x1b[K\r\n') + '\x1b[J')
  }
  const service = coordinator(workspace, next => {
    if (view.path !== next.path) {
      state.scroll = 0
      state.selection = workspace.files.findIndex(f => f.path === next.path)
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
    state.selection = index()
  }
  async function focus(i: number) {
    const file = workspace.files[i]
    if (!file) return
    tab(1)
    await service.focus(file.path)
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
    } else if (text === 'q') stopped.resolve()
    else if (text === '?') {
      state.help = !state.help
      state.scroll = 0
    } else if (key.name === 'escape') tab(1)
    else if (/^[123]$/.test(text)) tab(Number(text))
    else if (key.name === 'tab') tab((state.tab % 3) + 1)
    else if (key.name === 'up' || key.name === 'down') {
      const change = key.name === 'up' ? -1 : 1
      if (state.tab === 3 && !state.help)
        state.selection = Math.max(
          0,
          Math.min(workspace.files.length - 1, state.selection + change),
        )
      else state.scroll += change
    } else if (state.help) return
    else if (text === '/') {
      tab(2)
      state.search = true
    } else if (key.name === 'return' && state.tab === 3)
      await focus(state.selection)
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
    pending = pending
      .then(() => press(text, key))
      .catch(e => {
        state.message = e.message
      })
      .then(draw)
  }
  try {
    await service.start(initial)
    active = true
    stdout.write('\x1b[?1049h\x1b[?25l')
    emitKeypressEvents(stdin)
    stdin.setRawMode(true).on('keypress', keypress).resume()
    stdin.once('end', stopped.resolve)
    stdout.on('resize', draw)
    process.once('SIGTERM', stopped.resolve)
    process.once('SIGINT', stopped.resolve)
    draw()
    await stopped.promise
  } finally {
    const restore = active
    active = false
    stdin.off('keypress', keypress).off('end', stopped.resolve).pause()
    stdin.setRawMode(false)
    stdout.off('resize', draw)
    process.off('SIGTERM', stopped.resolve)
    process.off('SIGINT', stopped.resolve)
    if (restore) stdout.write('\x1b[0m\x1b[?25h\x1b[?1049l')
    await pending
    await service.close()
  }
}
