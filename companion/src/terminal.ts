import { stdin, stdout } from 'node:process'
import { createInterface } from 'node:readline'

import { coordinator, type View } from './coordinator.ts'
import {
  plain,
  readProgress,
  revealHint,
  transcript,
  type Checked,
} from './play.ts'
import type { Workspace } from './workspace.ts'

const commands =
  'hint · inventory [query] · levels · focus <number|path> · retry · quit'

export function inventory({ data, progress }: Checked, query: string) {
  const lines = []
  for (const [kind, tiles] of [
    ['Tactics', data.tactics],
    ['Theorems', data.theorems],
    ['Definitions', data.definitions],
  ] as const) {
    const names = tiles
      .filter(
        tile =>
          !tile.hidden &&
          !tile.disabled &&
          (!tile.locked ||
            progress.difficulty === 0 ||
            progress.inventory.includes(tile.name)) &&
          tile.name.toLowerCase().includes(query.toLowerCase()),
      )
      .map(tile => tile.name)
    if (names.length) lines.push(`${kind}: ${names.join(', ')}`)
  }
  return lines.join('\n') || 'No available items match.'
}

export function render(game: string, view: View) {
  const { path, checked, error } = view
  const lines = [`Lean4Game  /  ${game}`, path, '']
  if (error)
    lines.push(
      `Check failed: ${error}`,
      'Your file is unchanged. Save again or type retry.',
    )
  else if (!checked) lines.push('Checking…')
  else {
    const { data, result } = checked
    if (checked.unsaved) lines.push('Unsaved preview · save to record progress')
    if (data.title) lines.push(data.title)
    if (data.introduction) lines.push(data.introduction, '')
    lines.push(transcript(checked))
    if (result.completed && data.conclusion) lines.push('', data.conclusion)
  }
  return plain(lines.join('\n'))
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
  function draw(extra = '') {
    if (done) return
    if (tty) stdout.write('\x1b[2J\x1b[H')
    console.log(
      [render(workspace.game, view), plain(extra), commands]
        .filter(Boolean)
        .join('\n\n'),
    )
    if (tty) input.prompt(true)
  }
  const service = coordinator(workspace, next => {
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
      case 'help':
        return draw()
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
    await service.start(view.path)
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
    process.off('SIGINT', stop)
    process.off('SIGTERM', stop)
    await service.close()
  }
}
