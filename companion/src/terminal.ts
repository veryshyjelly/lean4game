import { stdin, stdout } from 'node:process'
import { createInterface } from 'node:readline'

import { coordinator, type View } from './coordinator.ts'
import { available } from './language.ts'
import {
  plain,
  readProgress,
  revealHint,
  proofView,
  type Checked,
} from './play.ts'
import type { Workspace } from './workspace.ts'

const help = `hint           Reveal one hint
inventory rw   Search unlocked items
levels         List levels and progress
focus 2        Select by number or path
next / prev    Move terminal focus
intro          Read the introduction
retry          Check again
quit           Close the terminal`

export function inventory(checked: Checked, query: string) {
  const { data } = checked
  const lines = []
  for (const [kind, tiles] of [
    ['Tactics', data.tactics],
    ['Theorems', data.theorems],
    ['Definitions', data.definitions],
  ] as const) {
    const names = tiles
      .filter(
        tile =>
          available(tile, checked) &&
          tile.name.toLowerCase().includes(query.toLowerCase()),
      )
      .map(tile => tile.name)
    if (names.length) lines.push(`${kind}: ${names.join(', ')}`)
  }
  return lines.join('\n') || 'No available items match.'
}

type Display = {
  columns?: number
  color?: boolean
  checking?: boolean
  next?: string
}

export function render(game: string, view: View, display: Display = {}) {
  const { path, checked, error } = view
  const width = Math.min(64, Math.max(12, (display.columns ?? 44) - 1))
  // Color only trusted labels. Strip control sequences before styling any game text.
  const label = (text: string, code = '1;36') =>
    display.color ? `\x1b[${code}m${plain(text)}\x1b[0m` : plain(text)
  const lines = [label(game), plain(path), label('─'.repeat(width), '2')]
  const add = (...text: string[]) => lines.push(...text.map(plain))
  if (error) {
    lines.push(label('Check failed:', '1;31'))
    add(error, 'Save again or type retry.')
  } else if (!checked) lines.push(label('Checking…', '33'))
  else {
    const { data, result } = checked
    const { diagnostics, goals } = proofView(checked)
    if (data.title) lines.push(label(data.title, '1'))
    if (display.checking) lines.push(label('Checking… · previous result', '33'))
    else if (checked.unsaved)
      lines.push(
        label(
          result.completed ? 'Solved · save to finish' : 'Unsaved preview',
          '33',
        ),
      )
    else if (result.completed) lines.push(label('✓ Completed', '1;32'))
    else if (result.completedWithWarnings)
      lines.push(label('Warnings · not completed', '33'))
    if (!checked.proof.steps.length && data.introduction && !result.completed) {
      const intro = data.introduction.trim()
      const short = intro.split(/\n\s*\n/)[0]
      add(
        '',
        short.length > width * 3 || short !== intro
          ? `${short.slice(0, width * 3)}…  (intro)`
          : short,
      )
    }
    for (const { severity, message, position } of diagnostics) {
      const kind =
        severity === 1 ? 'Error' : severity === 2 ? 'Warning' : 'Note'
      const where = position
        ? ` · ${position.line + 1}:${position.character + 1}`
        : ''
      lines.push('', label(kind + where, severity === 1 ? '1;31' : '33'))
      add(message)
    }
    for (const [i, goal] of goals.entries()) {
      const number = goals.length > 1 ? ` ${i + 1}/${goals.length}` : ''
      lines.push(
        '',
        label(`Goal${number}${goal.userName ? ' · ' + goal.userName : ''}`),
      )
      for (const hyp of goal.hyps)
        add(
          `  ${hyp.names.join(' ')} : ${hyp.type}${hyp.value ? ' := ' + hyp.value : ''}`,
        )
      lines.push(label(`⊢ ${goal.type}`, '1'))
      if (goal.hints.length || goal.remaining) lines.push('')
      for (const hint of goal.hints)
        lines.push(`${label('Hint:', '1;35')} ${plain(hint.text)}`)
      if (goal.remaining)
        lines.push(
          label(
            checked.unsaved
              ? 'Save to reveal more hints'
              : `hint · ${goal.remaining} more available`,
            '2',
          ),
        )
    }
    if (result.completed && !checked.unsaved && !display.checking) {
      if (data.conclusion) add('', data.conclusion)
      if (display.next) lines.push('', label(`next → ${display.next}`, '32'))
    }
  }
  return lines.join('\n')
}

export async function terminal(workspace: Workspace, initial?: string) {
  let view: View = { path: initial ?? workspace.files[0].path }
  const tty = !!(stdin.isTTY && stdout.isTTY)
  const input = createInterface({
    input: stdin,
    output: stdout,
    terminal: tty,
    prompt: 'game › ',
  })
  let done = false
  let previous: View | undefined
  let panel = ''
  const index = () => workspace.files.findIndex(file => file.path === view.path)
  function draw(extra = '') {
    if (done) return
    panel = extra
    const checking =
      tty && !view.checked && !view.error && previous?.path === view.path
    const current = checking && previous ? previous : view
    const body = render(workspace.game, current, {
      columns: stdout.columns,
      color: tty && !process.env.NO_COLOR && process.env.TERM !== 'dumb',
      checking,
      next: workspace.files[index() + 1]?.path,
    })
    const footer = extra ? 'Enter · back' : 'hint · inventory · levels · help'
    const text = [body, plain(extra), footer].filter(Boolean).join('\n\n')
    stdout.write((tty ? '\x1b[2J\x1b[H' : '') + text + '\n')
    if (tty) input.prompt(true)
  }
  const resize = () => draw(panel)
  if (tty) stdout.on('resize', resize)
  const service = coordinator(workspace, next => {
    if (next.checked || next.error || next.path !== view.path)
      previous = next.checked ? next : undefined
    view = next
    draw()
  })
  const stop = () => {
    done = true
    input.close()
  }
  input.on('SIGINT', stop)
  process.once('SIGTERM', stop)
  process.once('SIGINT', stop)
  async function command(line: string) {
    const [name, ...args] = line.trim().split(/\s+/)
    const arg = args.join(' ')
    switch (name) {
      case '':
        return draw()
      case 'help':
      case '?':
        return draw(help)
      case 'intro':
        return draw(
          view.checked?.data.introduction || 'No introduction available.',
        )
      case 'next':
      case 'prev': {
        const file = workspace.files[index() + (name === 'next' ? 1 : -1)]
        if (!file)
          return draw(
            name === 'next'
              ? 'Last level in this game.'
              : 'First level in this game.',
          )
        return service.focus(file.path)
      }
      case 'retry':
        return service.focus(view.path)
      case 'focus': {
        const file = /^\d+$/.test(arg)
          ? workspace.files[Number(arg) - 1]?.path
          : arg
        if (!file) return draw('Use focus <number|path>.')
        return service.focus(file)
      }
      case 'levels': {
        const { data } = await readProgress(workspace)
        return draw(
          workspace.files
            .map(({ path, world, level }, i) => {
              const solved = data[world]?.[level]?.completed
              return `${view.path === path ? '›' : ' '} ${i + 1}. ${solved ? '✓' : '·'} ${path}`
            })
            .join('\n'),
        )
      }
      case 'hint':
      case 'inventory': {
        const checked = view.checked
        if (!checked) return draw('Wait for the current proof to be checked.')
        if (name === 'inventory') return draw(inventory(checked, arg))
        if (checked.unsaved)
          return draw('Save your proof before revealing a hint.')
        await revealHint(workspace, checked)
        return draw()
      }
      default:
        return draw('Unknown command. Use help.')
    }
  }
  try {
    // Subscribe before awaiting startup so piped commands or EOF cannot be lost.
    const lines = input[Symbol.asyncIterator]()
    await service.start(initial)
    while (!done) {
      const line = await lines.next()
      if (line.done || ['q', 'quit', 'exit'].includes(line.value.trim())) break
      try {
        await command(line.value)
      } catch (error) {
        draw((error as Error).message)
      }
    }
  } finally {
    stop()
    stdout.off('resize', resize)
    process.off('SIGINT', stop)
    process.off('SIGTERM', stop)
    await service.close()
  }
}
