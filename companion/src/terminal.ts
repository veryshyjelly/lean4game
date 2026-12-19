import { stdin, stdout } from 'node:process'
import { createInterface } from 'node:readline'

import { navigation } from '@lean4game/shared/navigation'

import { coordinator, type View } from './coordinator.ts'
import { dock } from './dock.ts'
import { inventory, render } from './panel.ts'
import { plain, readProgress, revealHint } from './play.ts'
import type { Workspace } from './workspace.ts'

const help = `hint           Reveal one hint
inventory rw   Search unlocked items
levels         List levels and progress
focus 2        Select by number or path
next / prev    Move terminal focus
intro          Read the introduction
retry          Check again
quit           Close the terminal`

export async function terminal(workspace: Workspace, initial?: string) {
  let view: View = { path: initial ?? workspace.files[0].path }
  if (stdin.isTTY && stdout.isTTY && process.env.TERM !== 'dumb')
    return dock(workspace, initial)
  const input = createInterface({ input: stdin, terminal: false })
  let done = false
  const index = () => workspace.files.findIndex(file => file.path === view.path)
  function draw(extra = '') {
    if (!done)
      console.log(
        [render(workspace.game, view), plain(extra)]
          .filter(Boolean)
          .join('\n\n'),
      )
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
        const active = workspace.files[index()]
        const graph = navigation(
          workspace.files,
          workspace.edges ?? [],
          await readProgress(workspace),
        )
        const next = graph.successors(active)
        if (name === 'next' && next.length > 1)
          return draw(
            'Choose a world with focus: ' + next.map(f => f.path).join(', '),
          )
        const file =
          name === 'next'
            ? next[0]
            : workspace.files.find(
                f => f.world === active.world && f.level === active.level - 1,
              )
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
    process.off('SIGINT', stop)
    process.off('SIGTERM', stop)
    await service.close()
  }
}
