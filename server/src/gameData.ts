import { existsSync, readFileSync } from 'node:fs'
import path from 'node:path'

import type { Response } from 'express'

import { gameId, isGameId, previousGameId } from '@lean4game/shared/api'
import { readConfig } from './config.js'
import { isDevMode } from './utils/devMode.js'
import { subfolders } from './utils/fs.js'
import { safeJoin } from './utils/path.js'

const server = path.resolve(import.meta.dirname, '..')
const games = path.resolve(server, process.env.GAMES_DIR ?? '../games')
const bundled = path.join(server, 'bundled-games')
const manifest = path.join(bundled, 'community.json')
const names: string[] = existsSync(manifest)
  ? JSON.parse(readFileSync(manifest, 'utf8'))
  : []
const community = new Set(names)
if (community.size !== names.length || !names.every(isGameId))
  throw new Error('Invalid or duplicate bundled game name')

const testGame = process.env.LEAN4GAME_TEST_GAME === 'true'
const fixture = path.resolve(server, '..', 'tests', 'fixtures', 'testgame')

export function gameDataFilePath(gamePath: string, filename: string) {
  return safeJoin(gamePath, '.lake', 'gamedata', filename)
}

/** Direct access and discovery must agree even if a volume shadows a bundle. */
function installedGame(name: string) {
  if (!isGameId(name) || name === 'compfiles-olympiad') return
  if (name === 'testgame') return testGame ? fixture : undefined
  const dir = path.join(community.has(name) ? bundled : games, name)
  if (existsSync(path.join(dir, '.lake', 'gamedata', 'game.json'))) return dir
  // Installed volumes are read-only. An old folder can still serve its new ID.
  const previous = previousGameId(name)
  if (!community.has(name) && previous && !existsSync(dir)) {
    const legacy = path.join(games, previous)
    if (existsSync(path.join(legacy, '.lake', 'gamedata', 'game.json'))) return legacy
  }
}

export function requireGame(name: string, res: Response) {
  const dir = installedGame(gameId(name.toLowerCase()))
  if (dir) return dir
  res.status(404).json({ error: 'Game not found' })
  return undefined
}

export function sharedGameServerMount(dir: string) {
  return dir === fixture ? '/lean' : undefined
}

export async function listGames(): Promise<string[]> {
  const config = await readConfig()
  const visible = new Set([...config.featuredGames.map(gameId), ...community])
  if (testGame && isDevMode()) visible.add('testgame')
  if (config.listImportedGames)
    for (const name of await subfolders(games)) visible.add(gameId(name))
  return [...visible].filter(installedGame).sort()
}
