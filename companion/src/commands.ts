// Named actions only: editor clients cannot inject arbitrary terminal input.
export const dockKeys = {
  chat: '1', inventory: '2', map: '3', cycle: 'tab',
  next: 'n', previous: 'p', hint: 'h', retry: 'r',
  up: 'up', down: 'down', left: 'left', right: 'right',
  select: 'return', back: 'escape', help: '?',
} as const

export type DockCommand = keyof typeof dockKeys

export function dockCommand(name: string): DockCommand {
  if (!Object.hasOwn(dockKeys, name))
    throw new Error(`Expected a dock command: ${Object.keys(dockKeys).join(', ')}`)
  return name as DockCommand
}
