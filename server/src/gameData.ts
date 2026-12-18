import { existsSync, readdirSync, readFileSync } from 'node:fs'
import fs from 'node:fs/promises'
import path from 'node:path'

import type { Response } from 'express'

import type { ApiGameData, ApiGameInfo } from '@lean4game/shared/api'
import { readConfig } from './config.js'
import { isDevMode } from './utils/devMode.js'
import { subfolders } from './utils/fs.js'
import { safeJoin } from './utils/path.js'

const GAMES_DIR = path.resolve(
  import.meta.dirname,
  '..',
  process.env.GAMES_DIR ?? 'games',
)
const TEST_GAME_PATH = path.resolve(
  import.meta.dirname,
  '..',
  '..',
  'cypress',
  'fixtures',
  'testgame',
)
const TEST_GAME_ENABLED = process.env.LEAN4GAME_TEST_GAME === 'true'
const REPO_PARENT_DIR = path.resolve(import.meta.dirname, '..', '..', '..')
const PILOT_OWNER = 'local-content'
const PILOT_REPO = 'compfiles-olympiad'
const BUNDLED_DIR = path.resolve(import.meta.dirname, '..', 'bundled-games')
const communityFile = path.join(BUNDLED_DIR, 'community.json')
// The ARM64 image includes the catalog manifest alongside its prebuilt games.
const community: string[] = existsSync(communityFile)
  ? JSON.parse(readFileSync(communityFile, 'utf8'))
  : []
// Only the opt-in development fixture builds the retired pilot.
const pilotId = `${PILOT_OWNER}/${PILOT_REPO}`
const pilotEnabled = existsSync(
  path.join(BUNDLED_DIR, pilotId, '.lake/gamedata/game.json'),
)
const bundled = new Map(
  community.map(id => [id, path.join(BUNDLED_DIR, id)] as const),
)
if (pilotEnabled) bundled.set(pilotId, path.join(BUNDLED_DIR, pilotId))

function bundledPath(owner: string, game: string) {
  return bundled.get(`${owner.toLowerCase()}/${game.toLowerCase()}`)
}

function isPilot(owner: string, game: string) {
  return (
    owner.toLowerCase() === PILOT_OWNER && game.toLowerCase() === PILOT_REPO
  )
}

export function sharedGameServerMount(owner: string, game: string) {
  if (isTestGame(owner, game) && TEST_GAME_ENABLED) return '/server/lean'
  if (pilotEnabled && isPilot(owner, game)) return '/lean'
  return undefined
}

function gamePathForId(owner: string, game: string) {
  if (isTestGame(owner, game))
    return TEST_GAME_ENABLED ? TEST_GAME_PATH : undefined
  if (!pilotEnabled && isPilot(owner, game)) return undefined
  return (
    bundledPath(owner, game) ??
    safeJoin(GAMES_DIR, owner.toLowerCase(), game.toLowerCase())
  )
}

/** The TestGame is only available as `test/testgame` */
export function isTestGame(owner: string, game: string) {
  return owner.toLowerCase() === 'test' && game.toLowerCase() === 'testgame'
}

/** returns the path to the game or writes a 404 if the game has not been found */
export function requireGame(owner: string, game: string, res: Response) {
  if (isTestGame(owner, game)) {
    if (TEST_GAME_ENABLED) return TEST_GAME_PATH
    res.status(404).json({ error: 'Game not found' })
    return undefined
  }

  if (owner.toLowerCase() === 'local') {
    if (isDevMode()) {
      // the game in the URL is lowercase, the folder may not be
      const folder = readdirSync(REPO_PARENT_DIR).find(
        name => name.toLowerCase() === game.toLowerCase(),
      )
      const localPath = folder && safeJoin(REPO_PARENT_DIR, folder)
      if (localPath && existsSync(localPath)) return localPath
    }
    res.status(404).json({ error: 'Game not found' })
    return undefined
  }

  const gamePath = gamePathForId(owner, game)
  const requiredPath = gamePath && gameDataFilePath(gamePath, 'game.json')
  if (requiredPath && existsSync(requiredPath)) return gamePath

  res.status(404).json({ error: 'Game not found' })
  return undefined
}

export function gameDataFilePath(gamePath: string, filename: string) {
  return safeJoin(gamePath, '.lake', 'gamedata', filename)
}

export function i18nFilePath(gamePath: string, lang: string) {
  return safeJoin(gamePath, '.i18n', lang, 'Game.json')
}

/**
 * The games for the landing page: the featured and bundled games, in dev mode the
 * opt-in Cypress fixture (`test/testgame`) and the local games next to this repository, and if
 * the config allows it all other installed games. Games without a `game.json` are skipped.
 */
export async function listGames(): Promise<ApiGameInfo[]> {
  const config = await readConfig()
  const games: ApiGameInfo[] = []

  function add(game: ApiGameInfo | undefined) {
    if (game) games.push(game)
  }

  const featured = new Set<string>()
  for (const entry of config.featuredGames) {
    // the games/ folders are lower case
    const owner = entry.owner.toLowerCase()
    const repo = entry.repo.toLowerCase()
    const gamePath = gamePathForId(owner, repo)
    if (featured.has(`${owner}/${repo}`) || !gamePath) continue
    featured.add(`${owner}/${repo}`)
    add(await gameInfo(owner, repo, gamePath, true))
  }

  for (const [id, gamePath] of bundled) {
    if (featured.has(id)) continue
    const [owner, repo] = id.split('/')
    add(await gameInfo(owner, repo, gamePath, false))
  }

  if (isDevMode()) {
    if (TEST_GAME_ENABLED && !featured.has('test/testgame')) {
      add(await gameInfo('test', 'testgame', TEST_GAME_PATH, false))
    }
    for (const repo of await subfolders(REPO_PARENT_DIR)) {
      add(
        await gameInfo('local', repo, path.join(REPO_PARENT_DIR, repo), false),
      )
    }
  }

  if (config.listImportedGames) {
    for (const owner of await subfolders(GAMES_DIR)) {
      for (const repo of await subfolders(path.join(GAMES_DIR, owner))) {
        if (isPilot(owner, repo) || isTestGame(owner, repo)) continue
        if (featured.has(`${owner}/${repo}`) || bundledPath(owner, repo))
          continue
        add(
          await gameInfo(owner, repo, path.join(GAMES_DIR, owner, repo), false),
        )
      }
    }
  }
  return games
}

/**
 * Read the `game.json` to send the tiles and setting of the featured games
 * to the landing page
 */
async function gameInfo(
  owner: string,
  repo: string,
  gamePath: string,
  featured: boolean,
): Promise<ApiGameInfo | undefined> {
  const filePath = gameDataFilePath(gamePath, 'game.json')
  if (!filePath) return undefined
  const gameJson = await fs
    .readFile(filePath, 'utf-8')
    .then(content => JSON.parse(content) as ApiGameData)
    .catch(() => undefined)
  if (!gameJson) return undefined
  return {
    owner,
    repo,
    featured,
    tile: gameJson.tile ?? null,
    settings: gameJson.settings ?? null,
  }
}
