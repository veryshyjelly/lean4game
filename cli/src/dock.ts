import { stdin, stdout } from 'node:process'
import { emitKeypressEvents, type Key } from 'node:readline'

import { navigation } from '@lean4game/shared/navigation'
import { levelRewards, type GameProgress } from '@lean4game/shared/progress'
import wrap from 'wrap-ansi'

import { dockKeys } from './commands.ts'
import { coordinator, type View } from './coordinator.ts'
import { items, statementFormatter } from './language.ts'
import { levelTitle, markdown } from './markdown.ts'
import { mouseInput, type Mouse } from './mouse.ts'
import { panels } from './panel.ts'
import { plain, proofView, revealHint, readProgress } from './play.ts'
import { gameClient, type Workspace } from './workspace.ts'
import { worldMap } from './world-map.ts'

const help = `1  Chat        h  Show hint
2  Inventory   /  Search items
3  Map         ↵  Open selection

↑ ↓   Scroll or select
← →   Move across map branches
n p   Next / previous level
r     Retry check
Esc   Back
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
    world: '',
    branches: false,
    progress: undefined as GameProgress | undefined,
    tab: 1,
    scroll: 0,
    selection: 0,
    search: false,
    query: '',
    message: '',
    help: false,
    checking: false,
    detail: '' as
      | string
      | { name: string; statement?: string | null; content?: string | null },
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
  // Reserve both edge cells even when a tab isn't selected. In plain terminals
  // the selection brackets occupy those same cells.
  const tabs = (
    width >= 28
      ? ['Chat', 'Inventory', 'Map']
      : width >= 22
        ? ['Chat', 'Inv', 'Map']
        : ['', '', '']
  )
    .map((name, i) => {
      const text = `${i + 1} ${name}`.trim()
      const active = state.tab === i + 1
      const label = active && !color ? `[${text}]` : ` ${text} `
      const start = targets.size + 2
      for (let x = start; x < start + label.length; x++) targets.set(x, i + 1)
      return paint(label, active ? '94;48;5;236' : '94')
    })
    .join('')
  const { checked } = view
  const current = workspace.files.findIndex(f => f.path === view.path)
  const progress = checked?.progress ??
    state.progress ?? {
      inventory: [],
      difficulty: 2,
      data: {},
      readIntro: false,
    }
  const graph = navigation(workspace.files, workspace.edges ?? [], progress)
  const active = workspace.files[current]
  const next = active ? graph.successors(active) : []
  const world =
    graph.worlds.length === 1
      ? graph.worlds[0]
      : graph.worlds.find(w => w.id === state.world)
  let diagram: ReturnType<typeof worldMap> | undefined
  const choices = state.branches
    ? graph.worlds.filter(w => next.some(f => f.world === w.id))
    : graph.worlds
  const proof = panels(workspace.game, view, {
    columns: width,
    color,
    compact: true,
    checking: state.checking,
  })
  let body = proof.body
  let footer = '[?] Help   [q] Quit'
  const statement = state.tab === 2 && checked && checked.data.theorems
    ? statementFormatter(checked)
    : (text: string) => text
  const entries =
    state.tab === 2 && !state.detail && checked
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
    const detail = state.detail
    body =
      typeof detail === 'string'
        ? markdown(detail, width, color)
        : [
            paint(plain(detail.name), '1;36'),
            detail.statement && paint(statement(plain(detail.statement)), '95'),
            detail.content &&
              markdown(
                detail.content.replace(/^\*\(lean docstring\)\*\\?\r?\n/, ''),
                width,
                color,
              ),
          ]
            .filter(Boolean)
            .join('\n\n')
    footer = '[Esc] Back to inventory'
  } else if (state.tab === 3 || state.tab === 2) {
    const levels = state.tab === 3
    const lines: string[] = []
    const count = levels
      ? (world?.levels.length ?? choices.length)
      : entries.length
    state.selection = Math.max(0, Math.min(state.selection, count - 1))
    // Headers and spacers have no mouse target. Wrapped descriptions and
    // statements share the target of their item, even after scrolling.
    function row(text: string, index?: number) {
      const parts = wrap(text, width, { hard: true, trim: false }).split('\n')
      lines.push(...parts)
      for (const _ of parts) rowIndex.push(index)
    }
    if (levels) {
      if (world && graph.worlds.length > 1) row(paint('‹ World map', '94'), -1)
      const title = world
        ? `${world.id.toUpperCase()} WORLD  ${world.solved}/${world.levels.length}`
        : state.branches
          ? 'CHOOSE A WORLD'
          : 'WORLD MAP'
      row(paint(plain(title), '36'))
      row('')
    }
    if (levels && !world && !state.branches) {
      diagram = worldMap(choices, active?.world, state.selection, width, paint)
      if (!diagram.full) lines[0] = paint('WORLD MAP · FOCUS', '36')
      selectedLine = lines.length + diagram.selectedLine
      lines.push(...diagram.lines)
      if (diagram.full && width >= 41)
        lines.push('', paint('✓ Done   ◉ Active   ◇ Open   ○ Locked', '2'))
    }
    let lastGroup = ''
    for (let i = 0; !diagram && i < count; i++) {
      const selected = i === state.selection
      if (!levels && entries[i].kind !== lastGroup) {
        if (lines.length) row('')
        lastGroup = entries[i].kind
        row(paint(plain(`${lastGroup}S`.toUpperCase()), '36'))
        row('')
      }
      if (selected) selectedLine = lines.length
      if (levels && !world) {
        const w = choices[i]
        row(
          paint(
            `${selected ? '›' : ' '} ${plain(w.id)}  ${w.solved}/${w.levels.length}`,
            selected ? '1;94' : '94',
          ),
          i,
        )
      } else if (levels && world) {
        const file = world.levels[i]
        const solved = graph.done(file)
        const locked = !graph.available(file)
        const marker = selected
          ? '›'
          : solved
            ? '✓'
            : file === active
              ? '•'
              : '·'
        const name =
          file.title ||
          (file === active ? checked?.data.title : null) ||
          `Level ${file.level}`
        const number = String(file.level).padStart(2, '0')
        row(
          paint(
            `${marker} ${number} ${levelTitle(name)}${selected && solved ? '  ✓' : ''}`,
            selected ? '1;94' : solved ? '32' : locked ? '2' : '94',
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
          if (summary) row(`  ${statement(summary)}`, i)
        }
      }
    }
    body = count
      ? lines.join('\n')
      : checked
        ? 'No available items match.'
        : body
    footer = levels
      ? '[Esc] Back  [Enter] Open'
      : state.search
        ? `/ ${plain(state.query)}▏`
        : state.query
          ? `[/] ${plain(state.query)}   [Enter] Docs`
          : '[/] Search   [Enter] Docs'
  } else if (view.error) footer = '[r] Retry   [q] Quit'
  else if (checked && !state.checking) {
    const remaining = proofView(checked).goals[0]?.remaining
    if (checked.unsaved && remaining) footer = 'Save before revealing hints'
    else if (checked.result.completed && !checked.unsaved) {
      const rewards = [...new Set(levelRewards(checked.data))]
      if (rewards.length)
        body +=
          '\n\n' + paint('UNLOCKED', '36') + '\n' +
          statementFormatter(checked)(plain(rewards.join(' · ')))
      if (next.length > 1) {
        body +=
          '\n\n' +
          paint('AVAILABLE WORLDS', '36') +
          '\n' +
          plain(next.map(f => f.world).join(' · '))
        footer = '[n] Choose world'
      } else if (next.length)
        footer = '[n] Next → ' + (next[0].title ? levelTitle(next[0].title) : plain(next[0].path))
      else if (graph.worlds.every(w => w.complete))
        footer = '✓ Game complete   [3] Map'
      else footer = '[3] World map'
    } else if (remaining) footer = '[h] Show hint   [?] Help'
  }
  if (view.manualOpen && state.tab === 1 && !state.help)
    body += '\n\n' + paint('Open: ' + plain(view.path), '2')
  if (state.message) footer = plain(state.message)
  const fold = (s: string) =>
    wrap(s.replaceAll('\t', '  '), width, { hard: true, trim: false }).split(
      '\n',
    )
  const header = ['', ...fold(tabs), '']
  if (footer.startsWith('[n] Next') && fold(footer).length > 1)
    footer = '[n] Next level'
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
    graph,
    world,
    choices,
    diagram,
    next,
    hit(x: number, y: number) {
      if (y === 2) return { tab: targets.get(x) }
      const row = y - header.length - 1
      if (diagram && row >= 0 && row < height)
        return {
          item: diagram.hit(x - 2, state.scroll + row - rowIndex.length),
        }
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
        if (state.tab === 3) return { key: x >= 14 ? 'return' : 'escape' }
        if (footer.startsWith('✓')) return { key: '3' }
        if (footer.startsWith('[n]')) return { key: 'n' }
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
  state.progress = await readProgress(workspace)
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
    if (next.checked) state.progress = next.checked.progress
    if (view.path !== next.path) {
      state.scroll = 0
      state.detail = ''
      state.selection = 0
      state.branches = false
      state.world = ''
    }
    state.checking =
      !!view.checked && next.path === view.path && !next.checked && !next.error
    if (!state.checking) view = next
    state.message = ''
    draw()
  }, 'terminal', undefined, command => queue(async () => {
    const key = dockKeys[command]
    if (state.search && command !== 'back') state.search = false
    if (command !== 'help' && command !== 'back') state.help = false
    await press(key.length === 1 ? key : '', { name: key })
  }))
  function tab(n: number) {
    state.tab = n
    state.scroll = 0
    state.help = false
    state.search = false
    state.detail = ''
    state.followSelection = true
    state.world = ''
    state.branches = false
    const active = workspace.files[index()]
    state.selection =
      n === 3 && frame
        ? frame.graph.worlds.length === 1
          ? active.level - 1
          : frame.graph.worlds.findIndex(w => w.id === active.world)
        : 0
  }
  async function focus(path: string) {
    await service.focus(path)
    tab(1)
  }
  async function select(i: number) {
    if (state.tab === 3 && frame) {
      if (i === -1) return tab(3)
      if (frame.world) {
        const file = frame.world.levels[i]
        if (!file) return
        if (!frame.graph.available(file)) {
          state.message = 'Finish the previous level first'
          return
        }
        return focus(file.path)
      }
      const choice = frame.choices[i]
      if (!choice) return
      if (choice.locked) {
        state.selection = i
        state.followSelection = true
        state.message = 'Needs ' + choice.missing.join(' + ')
        return
      }
      if (state.branches && choice.next) return focus(choice.next.path)
      state.world = choice.id
      state.scroll = 0
      state.followSelection = true
      const active = workspace.files[index()]
      state.selection =
        (active.world === choice.id
          ? active.level
          : (choice.next?.level ?? 1)) - 1
      return
    }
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
    state.detail = {
      name: item.tile.displayName || item.tile.name,
      statement: doc.statement,
      content: doc.content,
    }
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
    } else if (key.name === 'escape')
      tab(state.tab === 3 && (state.world || state.branches) ? 3 : 1)
    else if (/^[123]$/.test(text)) tab(Number(text))
    else if (key.name === 'tab') tab((state.tab % 3) + 1)
    else if (
      frame?.diagram &&
      ['up', 'down', 'left', 'right'].includes(key.name ?? '')
    ) {
      state.followSelection = true
      state.selection = frame.diagram.move(key.name!)
    } else if (key.name === 'up' || key.name === 'down') {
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
    else if (text === 'n' && frame) {
      if (state.checking || view.checked?.unsaved) {
        state.message = 'Save and wait for the check'
        return
      }
      if (frame.next.length === 1) await focus(frame.next[0].path)
      else if (frame.next.length > 1) {
        tab(3)
        state.branches = true
        state.selection = 0
      } else tab(3)
    } else if (text === 'p') {
      const active = workspace.files[index()]
      const previous = workspace.files.find(
        f => f.world === active.world && f.level === active.level - 1,
      )
      if (previous) await focus(previous.path)
      else tab(3)
    } else if (text === 'r') await focus(view.path)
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
    return pending
  }
  const input = mouseInput(event => queue(() => mouse(event)))
  try {
    await service.start(initial)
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
