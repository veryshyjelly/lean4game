import { createHash, randomUUID } from 'node:crypto'
import {
  lstat,
  mkdir,
  readFile,
  readdir,
  realpath,
  rename,
  rm,
  writeFile,
} from 'node:fs/promises'
import { homedir } from 'node:os'
import { join, resolve } from 'node:path'

import { gameId, isGameId, previousGameId, type ApiGameData } from '@lean4game/shared/api'
import { createGameClient } from '@lean4game/shared/client'
import type { Edge } from '@lean4game/shared/navigation'

import { question } from './question.ts'

export interface LevelFile {
  path: string
  world: string
  title?: string
  level: number
}

interface Manifest {
  version: 2
  server: string
  game: string
  edges?: Edge[]
  files: LevelFile[]
}

export interface Workspace extends Manifest {
  root: string
}

const metadata = '.lean4game'
const defaultTrust = join(homedir(), metadata)

// Never follow a redirect when a workspace is bound to an explicit server.
export function gameClient(server: string) {
  return createGameClient(server, (url, init) =>
    fetch(url, { ...init, redirect: 'error' }),
  )
}

export function serverUrl(input: string) {
  const url = new URL(input)
  if (
    !['https:', 'http:'].includes(url.protocol) ||
    url.username ||
    url.password ||
    url.search ||
    url.hash
  ) {
    throw new Error(
      'Expected an HTTP(S) server root without credentials, query or fragment',
    )
  }
  return url.href.replace(/\/+$/, '')
}

/** Use world keys, not translated titles or the order of the world tree. */
export function levelFiles(data: ApiGameData): LevelFile[] {
  const files: LevelFile[] = []
  const folders = new Set<string>()
  for (const [world, size] of Object.entries(data.worldSize ?? {})) {
    if (
      !world.trim() ||
      /[\p{Cc}\\/"]/u.test(world) ||
      world.startsWith('.') ||
      world.endsWith('.')
    ) {
      throw new Error(`Unsafe world identifier: ${JSON.stringify(world)}`)
    }
    const folder = encodeURIComponent(world)
    if (folder.length > 240 || folders.has(folder.toLowerCase()))
      throw new Error(`Invalid or colliding folder: ${folder}`)
    folders.add(folder.toLowerCase())
    if (!Number.isSafeInteger(size) || size < 0 || files.length + size > 10000)
      throw new Error('Invalid level count')
    for (let level = 1; level <= size; level++) {
      const title =
        data.worlds?.nodes?.[world]?.levels?.[level - 1]?.title?.trim()
      const slug = title
        ?.toLowerCase()
        .replace(/[^a-z0-9]+/g, '_')
        .slice(0, 56)
        .replace(/^_+|_+$/g, '')
      files.push({
        ...(title ? { title } : {}),
        path: `${folder}/${String(level).padStart(2, '0')}${slug ? '_' + slug : ''}.leangame`,
        world,
        level,
      })
    }
  }
  if (!files.length) throw new Error('Game has no playable levels')
  return files
}

async function exists(path: string, directory = false) {
  const stat = await lstat(path).catch(error => {
    if (error.code !== 'ENOENT') throw error
  })
  if (!stat) return false
  if (directory ? !stat.isDirectory() : !stat.isFile() || stat.nlink !== 1)
    throw new Error(`Unsafe workspace path: ${path}`)
  return true
}

async function directory(path: string) {
  if (!(await exists(path, true))) await mkdir(path, { mode: 0o700 })
}

export async function atomicWrite(path: string, contents: string) {
  const temp = `${path}.${randomUUID()}.tmp`
  await writeFile(temp, contents, { flag: 'wx', mode: 0o600 })
  try {
    await rename(temp, path)
  } finally {
    await rm(temp, { force: true })
  }
}

// The trust store is private to the user, never read from workspace settings.
// Include directory identity because Docker mounts different folders at /app/proofs.
async function pinPath(root: string, trust: string) {
  const { ino } = await lstat(root, { bigint: true })
  const key = createHash('sha256').update(`${root}:${ino}`).digest('hex')
  return join(trust, `${key}.json`)
}

export async function loadWorkspace(
  dir: string,
  trust = defaultTrust,
): Promise<Workspace> {
  const root = await realpath(dir)
  const meta = join(root, metadata)
  const path = join(meta, 'manifest.json')
  if (!(await exists(meta, true)) || !(await exists(path)))
    throw new Error('No game manifest; run open first')
  const raw = await readFile(path, 'utf8')
  const pin = await pinPath(root, trust)
  if (!(await exists(pin)) || raw !== (await readFile(pin, 'utf8')))
    throw new Error(
      'Untrusted workspace or modified manifest; verify the game and server before opening',
    )
  // Only migrate after comparing the entire file to the private trust record.
  // `open` persists the new format with the same proof paths and pinned server.
  const manifest: Omit<Manifest, 'version'> & { version: number } = JSON.parse(raw)
  if (manifest.version === 1) {
    const parts = manifest.game.split('/')
    if (parts.length !== 2 || !parts.every(part => isGameId(part.toLowerCase())))
      throw new Error('Invalid legacy game ID')
    manifest.game = parts[1].toLowerCase()
  } else if (manifest.version !== 2) throw new Error('Unsupported manifest version')
  if (!isGameId(manifest.game)) throw new Error('Invalid game ID')
  return { ...manifest, version: 2, game: gameId(manifest.game), root }
}

/** Exact registration only. Recheck the filesystem even after loading a trusted manifest. */
export async function resolveLevel(workspace: Workspace, filename: string) {
  const path = resolve(workspace.root, filename)
  const entry = workspace.files.find(
    file => join(workspace.root, file.path) === path,
  )
  if (!entry) return undefined
  if (
    !(await exists(join(workspace.root, entry.path.split('/')[0]), true)) ||
    !(await exists(path))
  )
    return undefined
  return entry
}

export function graphEdges(data: ApiGameData): Edge[] {
  return (data.worlds?.edges ?? []).map(([from, to]) => [from, to])
}
export function firstLevel(workspace: Workspace) {
  const dependent = new Set(workspace.edges?.map(([, id]) => id))
  const first = workspace.files.find(file => !dependent.has(file.world))
  if (!first) throw new Error('No starting world in game graph')
  return first
}

/** Never construct a path from a focus request. Only create exact manifest entries. */
export async function materialize(workspace: Workspace, filename: string) {
  const file = workspace.files.find(f => f.path === filename)
  if (!file) throw new Error('Not a registered proof')
  if (await resolveLevel(workspace, filename)) return file
  const data = await gameClient(workspace.server).getLevel(
    workspace.game,
    file.world,
    file.level,
  )
  await directory(join(workspace.root, file.path.split('/')[0]))
  await writeFile(join(workspace.root, file.path), question(file, data), {
    flag: 'wx',
    mode: 0o600,
  })
  return file
}

/** Installed launcher: do not adopt unrelated folders or links. */
export async function libraryFolder(library: string, game: string) {
  if (!isGameId(game)) throw new Error('Invalid game ID')
  const root = join(library, game)
  // Trust records are bound to the original absolute path and inode. Never move it.
  const previous = previousGameId(game)
  if (previous && !(await exists(root, true))) {
    const old = join(library, previous)
    if ((await exists(old, true)) && (await exists(join(old, metadata, 'manifest.json'))))
      return old
  }
  if (
    (await exists(root, true)) &&
    !(await exists(join(root, metadata, 'manifest.json'))) &&
    (await readdir(root)).length
  )
    throw new Error('Refusing to use an unrelated folder.')
  return root
}

export async function openWorkspace(
  dir: string,
  url: string,
  game: string,
  trust = defaultTrust,
) {
  const server = serverUrl(url)
  if (!isGameId(game)) throw new Error('Expected a short game name')
  await mkdir(dir, { recursive: true })
  const root = await realpath(dir)
  const meta = join(root, metadata)
  const path = join(meta, 'manifest.json')
  const previous =
    (await exists(meta, true)) && (await exists(path))
      ? await loadWorkspace(root, trust)
      : undefined
  if (previous && (previous.game !== game || previous.server !== server))
    throw new Error(
      'This workspace belongs to another game or server; choose a new directory',
    )
  const client = gameClient(server)
  const data = await client.getGame(game)
  const files = levelFiles(data)
  const edges = graphEdges(data)
  const registered = new Map(
    previous?.files.map(file => [
      JSON.stringify([file.world, file.level]),
      file,
    ]),
  )
  for (const file of files) {
    const old = registered.get(JSON.stringify([file.world, file.level]))
    if (old) file.path = old.path
    const folder = join(root, file.path.split('/')[0])
    if (
      (await exists(folder, true)) &&
      (await exists(join(root, file.path))) &&
      !old
    )
      throw new Error(`Refusing to adopt an existing file: ${file.path}`)
  }
  const manifest: Manifest = { version: 2, server, game, files, edges }
  const workspace = { ...manifest, root }
  await materialize(workspace, firstLevel(workspace).path)
  const raw = JSON.stringify(manifest, null, 2) + '\n'
  await directory(meta)
  await mkdir(trust, { recursive: true, mode: 0o700 })
  await atomicWrite(await pinPath(root, trust), raw)
  await atomicWrite(path, raw)
  return { ...manifest, root }
}

/** Save files are separate from editable proofs; never follow a link into user data. */
export async function progressPath(workspace: Workspace) {
  const meta = join(workspace.root, metadata)
  if (!(await exists(meta, true))) throw new Error('Workspace metadata removed')
  const path = join(meta, 'progress.json')
  return { path, present: await exists(path) }
}

/** Socket lives with the trusted user records, never inside the proof tree. */
export async function socketPath(workspace: Workspace, trust = defaultTrust) {
  return (await pinPath(workspace.root, trust)).replace(/\.json$/, '.sock')
}
