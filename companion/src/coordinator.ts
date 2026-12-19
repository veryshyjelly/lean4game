import { once } from 'node:events'
import { watch, type FSWatcher } from 'node:fs'
import { lstat, unlink } from 'node:fs/promises'
import { createConnection, createServer, type Server } from 'node:net'
import { join } from 'node:path'

import { createPlayer, type Checked } from './play.ts'
import { resolveLevel, socketPath, type Workspace } from './workspace.ts'

export type View = { path: string; checked?: Checked; error?: string }

/** One focus per workspace. Pending checks never publish over a later focus. */
export function coordinator(
  workspace: Workspace,
  publish: (view: View) => void,
) {
  const player = createPlayer(workspace)
  const registered = new Set(workspace.files.map(f => f.path))
  const watchers: FSWatcher[] = []
  let revision = 0
  let closed = false
  let timeout: NodeJS.Timeout | undefined
  let keepalive: NodeJS.Timeout | undefined
  let server: Server | undefined

  function select(path: string, wait: number) {
    if (closed) return
    const current = ++revision
    clearTimeout(timeout)
    player.cancel()
    publish({ path })
    timeout = setTimeout(async () => {
      try {
        const checked = await player.check(path)
        if (current === revision) publish({ path, checked })
      } catch (error) {
        if (current === revision)
          publish({ path, error: (error as Error).message })
      }
    }, wait)
  }

  async function focus(filename: string) {
    const file = await resolveLevel(workspace, filename)
    if (!file)
      throw new Error(
        'Not a registered proof. Use levels to see the available paths.',
      )
    select(file.path, 0)
    return file.path
  }

  async function start(path: string, trust?: string) {
    server = await listen(await socketPath(workspace, trust), focus)
    // Watch directories, not file descriptors: editors commonly rename a new file over the old one.
    for (const folder of new Set(
      workspace.files.map(f => f.path.split('/')[0]),
    )) {
      const dir = join(workspace.root, folder)
      if (!(await lstat(dir)).isDirectory())
        throw new Error(`Not a world directory: ${folder}`)
      const watcher = watch(dir, (_, name) => {
        const path = `${folder}/${name}`
        if (name && registered.has(path)) select(path, 140)
      })
      watcher.on('error', error =>
        publish({ path: folder, error: error.message }),
      )
      watchers.push(watcher)
    }
    keepalive = setInterval(() => {
      void player.keepAlive().catch(() => {})
    }, 60000)
    await focus(path)
  }

  async function close() {
    closed = true
    revision++
    clearTimeout(timeout)
    clearInterval(keepalive)
    for (const watcher of watchers) watcher.close()
    server?.close()
    await player.close()
  }
  return { start, focus, close }
}

async function listen(path: string, focus: (file: string) => Promise<string>) {
  if (Buffer.byteLength(path) > 103)
    throw new Error('Coordinator socket path too long')
  const server = createServer({ allowHalfOpen: true }, socket => {
    let file = ''
    socket.setTimeout(3000, () => socket.destroy())
    socket.on('error', () => socket.destroy())
    socket.setEncoding('utf8')
    socket.on('data', chunk => {
      file += chunk
      if (file.length > 4096) socket.destroy()
    })
    socket.on('end', async () => {
      try {
        socket.end(JSON.stringify({ path: await focus(file) }))
      } catch (error) {
        socket.end(JSON.stringify({ error: (error as Error).message }))
      }
    })
  })
  async function bind() {
    server.listen(path)
    await once(server, 'listening')
  }
  try {
    await bind()
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code !== 'EADDRINUSE') throw error
    const probe = createConnection(path)
    try {
      await once(probe, 'connect')
      throw new Error(
        'Terminal already running for this workspace; use focus instead',
      )
    } catch (error) {
      if (
        (error as NodeJS.ErrnoException).code !== 'ECONNREFUSED' ||
        !(await lstat(path)).isSocket()
      )
        throw error
      await unlink(path)
      await bind()
    } finally {
      probe.destroy()
    }
  }
  return server
}

export async function requestFocus(
  workspace: Workspace,
  file: string,
  trust?: string,
) {
  const socket = createConnection(await socketPath(workspace, trust))
  socket.setTimeout(5000, () => socket.destroy(new Error('Focus timed out')))
  socket.end(file)
  let reply = ''
  for await (const chunk of socket) reply += chunk
  const response = JSON.parse(reply)
  if (response.error) throw new Error(response.error)
  return response.path as string
}
