import { once } from 'node:events'
import { watchFile, unwatchFile } from 'node:fs'
import { lstat, unlink } from 'node:fs/promises'
import { createConnection, createServer, type Socket } from 'node:net'
import { join } from 'node:path'

import { parseProof } from '@lean4game/shared/proof'
import {
  createMessageConnection,
  type MessageConnection,
} from 'vscode-jsonrpc/node'

import { createPlayer, type Checked } from './play.ts'
import { resolveLevel, socketPath, type Workspace } from './workspace.ts'

export type View = {
  path: string
  checked?: Checked
  error?: string
  version?: number
}
type Role = 'terminal' | 'editor'
type BufferState = { text: string; version: number }
type Edit = { path: string; buffer?: BufferState; save?: boolean }

/** One scheduler per trusted workspace, hosted by whichever client starts first. */
function host(workspace: Workspace) {
  const player = createPlayer(workspace)
  const clients = new Map<Role, MessageConnection>()
  const buffers = new Map<string, BufferState>()
  const unwatch: (() => void)[] = []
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
  function select(path: string, wait = 0) {
    const current = ++revision
    clearTimeout(timer)
    player.cancel()
    const buffer = buffers.get(path)
    const state = { path, version: buffer?.version }
    busy = true
    savePending = false
    publish(state)
    timer = setTimeout(async () => {
      try {
        const checked = await player.check(path, buffer?.text)
        if (current !== revision) return
        busy = false
        if (savePending && checked.unsaved) return select(path)
        publish({ ...state, checked })
      } catch (error) {
        if (current === revision) {
          busy = false
          publish({ ...state, error: (error as Error).message })
        }
      }
    }, wait)
  }
  function watch() {
    // Bind mounts may drop native change events. Live documents use didSave instead.
    for (const file of workspace.files) {
      const path = join(workspace.root, file.path)
      const changed = () => {
        if (!buffers.has(file.path)) select(file.path, 120)
      }
      watchFile(path, { interval: 450 }, changed)
      unwatch.push(() => unwatchFile(path, changed))
    }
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
    const file = await resolveLevel(workspace, filename)
    if (!file)
      throw new Error(
        'Not a registered proof. Use levels to see the available paths.',
      )
    select(file.path)
    return file.path
  }
  const server = createServer(socket => {
    const rpc = createMessageConnection(socket, socket)
    let role: Role | undefined
    async function leave() {
      if (!role) return
      clients.delete(role)
      if (role === 'terminal') for (const stop of unwatch.splice(0)) stop()
      else {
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
    rpc.onRequest('attach', (kind: Role) => {
      if (role || clients.has(kind))
        throw new Error(`${kind} already running for this workspace`)
      role = kind
      clients.set(kind, rpc)
      keepalive ??= setInterval(
        () => void player.keepAlive().catch(() => {}),
        60000,
      )
      if (kind === 'terminal') watch()
      if (view) void rpc.sendNotification('view', view)
      return view?.path ?? null
    })
    rpc.onRequest('focus', ({ path }: { path: string }) => focus(path))
    rpc.onNotification('edit', (event: Edit) => {
      if (role === 'editor') edit(event)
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
  const server = host(workspace)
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
) {
  let socket: Socket | undefined
  let rpc: MessageConnection | undefined
  async function start(path?: string, trust?: string) {
    socket = await joinHost(workspace, await socketPath(workspace, trust))
    rpc = createMessageConnection(socket, socket)
    rpc.onNotification('view', (view: View) => {
      // Source maps contain functions, so rebuild them on the receiving side.
      if (view.checked) view.checked.proof = parseProof(view.checked.text)
      publish(view)
    })
    rpc.listen()
    const current = await rpc.sendRequest<string | null>('attach', role)
    if (path || (!current && role === 'terminal'))
      await focus(path ?? workspace.files[0].path)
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
  return { start, focus, edit, close }
}

export async function requestFocus(
  workspace: Workspace,
  file: string,
  trust?: string,
) {
  const socket = await connect(await socketPath(workspace, trust))
  const rpc = createMessageConnection(socket, socket)
  socket.setTimeout(5000, () => socket.destroy(new Error('Focus timed out')))
  rpc.listen()
  try {
    return await rpc.sendRequest<string>('focus', { path: file })
  } finally {
    rpc.dispose()
    socket.destroy()
  }
}
