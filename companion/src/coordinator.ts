import { once } from 'node:events'
import { watchFile, unwatchFile } from 'node:fs'
import { lstat, readFile, unlink } from 'node:fs/promises'
import { createConnection, createServer, type Socket } from 'node:net'
import { join, resolve } from 'node:path'

import { navigation } from '@lean4game/shared/navigation'
import {
  createMessageConnection,
  type MessageConnection,
} from 'vscode-jsonrpc/node'

import { dockCommand, type DockCommand } from './commands.ts'
import { createPlayer, readProgress, type Checked } from './play.ts'
import { parseDocument } from './question.ts'
import {
  atomicWrite,
  gameClient,
  graphEdges,
  materialize,
  resolveLevel,
  socketPath,
  type Workspace,
} from './workspace.ts'

export type View = {
  path: string
  manualOpen?: boolean
  checked?: Checked
  error?: string
  version?: number
}
type Role = 'terminal' | 'editor'
type BufferState = { text: string; version: number }
type Edit = { path: string; buffer?: BufferState; save?: boolean }

export async function resumeLevel(workspace: Workspace, sessionPath: string) {
  const saved = await readFile(sessionPath, 'utf8').catch(() => '')
  const graph = navigation(
    workspace.files,
    workspace.edges ?? [],
    await readProgress(workspace),
  )
  const last = workspace.files.find(
    file => file.path === saved && graph.available(file),
  )
  return (
    last ?? graph.worlds.find(w => w.next)?.next ?? graph.worlds[0].levels[0]
  )
}

/** One scheduler per trusted workspace, hosted by whichever client starts first. */
function host(workspace: Workspace, sessionPath: string) {
  const player = createPlayer(workspace)
  const clients = new Map<Role, MessageConnection>()
  const buffers = new Map<string, BufferState>()
  const unwatch = new Map<string, () => void>()
  let saving = Promise.resolve()
  let lastPath = ''
  let timer: NodeJS.Timeout | undefined, keepalive: NodeJS.Timeout | undefined
  let revision = 0
  let view: View | undefined
  let busy = false
  let savePending = false
  function publish(next: View) {
    view = next
    for (const client of clients.values())
      void client.sendNotification('view', next).catch(() => {})
  }
  function remember(path: string) {
    if (lastPath !== path && clients.has('terminal')) {
      lastPath = path
      saving = saving
        .then(() => atomicWrite(sessionPath, path))
        .catch(() => {
          lastPath = ''
        })
    }
  }
  function select(path: string, wait = 0, manualOpen = false) {
    remember(path)
    const current = ++revision
    clearTimeout(timer)
    player.cancel()
    const buffer = buffers.get(path)
    const state = { path, manualOpen, version: buffer?.version }
    busy = true
    savePending = false
    publish(state)
    timer = setTimeout(async () => {
      try {
        const checked = await player.check(path, buffer?.text)
        if (current !== revision) return
        busy = false
        if (savePending && checked.unsaved) return select(path)
        publish({ ...state, manualOpen: view?.manualOpen, checked })
      } catch (error) {
        if (current === revision) {
          busy = false
          publish({ ...state, error: (error as Error).message })
        }
      }
    }, wait)
  }
  function watch(filename: string) {
    if (!clients.has('terminal') || unwatch.has(filename)) return
    const path = join(workspace.root, filename)
    const changed = () => {
      if (!buffers.has(filename)) select(filename, 120)
    }
    watchFile(path, { interval: 450 }, changed)
    unwatch.set(filename, () => unwatchFile(path, changed))
  }
  function edit({ path, buffer, save }: Edit) {
    if (!workspace.files.some(file => file.path === path)) return
    const old = buffers.get(path)
    if (save) {
      if (!old) return
      if (view?.path === path) {
        if (busy) {
          savePending = true
          return
        }
        if (view.checked && !view.checked.unsaved) return
      }
      select(path)
    } else if (buffer) {
      if (old && old.version >= buffer.version) return
      buffers.set(path, buffer)
      select(path, 150)
    } else if (
      buffers.delete(path) &&
      view?.path === path &&
      (busy || view.checked?.unsaved)
    )
      select(path)
  }
  async function focus(filename: string) {
    const entry = workspace.files.find(
      f => join(workspace.root, f.path) === resolve(workspace.root, filename),
    )
    if (!entry)
      throw new Error('Not a registered proof. Use the map to select a level.')
    if (!(await resolveLevel(workspace, entry.path))) {
      const graph = navigation(
        workspace.files,
        workspace.edges ?? [],
        await readProgress(workspace),
      )
      if (!graph.available(entry))
        throw new Error('Locked level. Complete its prerequisites first.')
    }
    const file = await materialize(workspace, entry.path)
    watch(file.path)
    const editor = clients.get('editor')
    select(file.path, 0, !editor)
    if (editor)
      void editor.sendNotification('show', { path: file.path }).catch(() => {})
    return file.path
  }
  const server = createServer(socket => {
    const rpc = createMessageConnection(socket, socket)
    let role: Role | undefined
    async function leave() {
      if (!role) return
      clients.delete(role)
      if (role === 'terminal') {
        for (const stop of unwatch.values()) stop()
        unwatch.clear()
        await saving
      } else {
        const active = view && buffers.has(view.path)
        buffers.clear()
        if (active && view && clients.size && (busy || view.checked?.unsaved))
          select(view.path)
      }
      role = undefined
      if (clients.size) return
      revision++
      clearTimeout(timer)
      clearInterval(keepalive)
      server.close()
      await player.close()
    }
    rpc.onRequest('attach', async (kind: Role) => {
      if (role || clients.has(kind))
        throw new Error(`${kind} already running for this workspace`)
      role = kind
      clients.set(kind, rpc)
      keepalive ??= setInterval(
        () => void player.keepAlive().catch(() => {}),
        60000,
      )
      if (kind === 'terminal') {
        if (view) remember(view.path)
        for (const file of workspace.files)
          if (await resolveLevel(workspace, file.path)) watch(file.path)
      }
      if (view) void rpc.sendNotification('view', view)
      return view?.path ?? null
    })
    rpc.onRequest('resume', async () =>
      focus((await resumeLevel(workspace, sessionPath)).path),
    )
    rpc.onRequest('focus', ({ path }: { path: string }) => focus(path))
    rpc.onRequest('command', async ({ name }: { name: string }) => {
      const command = dockCommand(name)
      const terminal = clients.get('terminal')
      if (!terminal) throw new Error('Start lean4game in the project terminal first')
      return terminal.sendRequest('dockCommand', { name: command })
    })
    rpc.onNotification('edit', (event: Edit) => {
      if (role === 'editor') edit(event)
    })
    rpc.onNotification('manualOpen', ({ path }: { path: string }) => {
      if (role === 'editor' && view?.path === path)
        publish({ ...view, manualOpen: true })
    })
    rpc.onRequest('detach', leave)
    rpc.onClose(() => {
      void leave().catch(() => {})
      rpc.dispose()
    })
    rpc.listen()
  })
  return server
}

async function connect(path: string) {
  const socket = createConnection(path)
  await once(socket, 'connect')
  return socket
}
async function joinHost(workspace: Workspace, path: string) {
  if (Buffer.byteLength(path) > 103)
    throw new Error('Coordinator socket path too long')
  try {
    return await connect(path)
  } catch (error) {
    const code = (error as NodeJS.ErrnoException).code
    if (code === 'ECONNREFUSED' && (await lstat(path)).isSocket())
      await unlink(path)
    else if (code !== 'ENOENT') throw error
  }
  const server = host(workspace, path + '.last')
  try {
    server.listen(path)
    await once(server, 'listening')
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code !== 'EADDRINUSE') throw error
  }
  return connect(path)
}

export function coordinator(
  workspace: Workspace,
  publish: (view: View) => void,
  role: Role = 'terminal',
  show?: (path: string) => Promise<boolean>,
  onCommand?: (name: DockCommand) => Promise<void>,
) {
  let socket: Socket | undefined
  let rpc: MessageConnection | undefined
  async function start(path?: string, trust?: string) {
    // Enrich old numeric manifests in memory only. Never change trusted paths.
    if (!workspace.edges) {
      const data = await gameClient(workspace.server).getGame(workspace.game)
      workspace.edges = graphEdges(data)
      for (const file of workspace.files)
        file.title =
          data.worlds?.nodes?.[file.world]?.levels?.[file.level - 1]?.title
    }
    socket = await joinHost(workspace, await socketPath(workspace, trust))
    rpc = createMessageConnection(socket, socket)
    rpc.onNotification('view', (view: View) => {
      // Source maps contain functions, so rebuild them on the receiving side.
      if (view.checked) view.checked.proof = parseDocument(view.checked.text)
      publish(view)
    })
    if (onCommand)
      rpc.onRequest('dockCommand', async ({ name }: { name: string }) => {
        await onCommand(dockCommand(name))
        return null
      })
    if (show)
      rpc.onNotification('show', async ({ path }: { path: string }) => {
        if (!(await show(path)))
          await rpc?.sendNotification('manualOpen', { path })
      })
    rpc.listen()
    const current = await rpc.sendRequest<string | null>('attach', role)
    if (path) await focus(path)
    else if (!current && role === 'terminal') await rpc.sendRequest('resume')
  }
  function focus(path: string) {
    return rpc!.sendRequest<string>('focus', { path })
  }
  function edit(event: Edit) {
    return rpc!.sendNotification('edit', event)
  }
  async function close() {
    try {
      await rpc?.sendRequest('detach')
    } finally {
      rpc?.dispose()
      socket?.destroy()
    }
  }
  function command(name: DockCommand) {
    return rpc!.sendRequest('command', { name })
  }
  return { start, focus, edit, command, close }
}

export function requestFocus(workspace: Workspace, path: string, trust?: string) {
  return request<string>(workspace, 'focus', { path }, trust)
}

export function requestCommand(workspace: Workspace, name: string, trust?: string) {
  return request<null>(workspace, 'command', { name: dockCommand(name) }, trust)
}

async function request<T>(
  workspace: Workspace,
  method: string,
  params: object,
  trust?: string,
) {
  const socket = await connect(await socketPath(workspace, trust))
  const rpc = createMessageConnection(socket, socket)
  socket.setTimeout(5000, () => socket.destroy(new Error('Companion request timed out')))
  rpc.listen()
  try {
    return await rpc.sendRequest<T>(method, params)
  } finally {
    rpc.dispose()
    socket.destroy()
  }
}
