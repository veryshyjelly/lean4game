import path from 'node:path'

import express from 'express'

import type { ApiClientConfig, ApiLeanInstance } from '@lean4game/shared/api'
import { isProofCheckInput } from '@lean4game/shared/check'
import { serveClient } from './client.js'
import { readConfig } from './config.js'
import {
  gameDataFilePath,
  i18nFilePath,
  listGames,
  requireGame,
  sharedGameServerMount,
} from './gameData.js'
import {
  getInstance,
  startInstance,
  stopInstance,
  touchInstance,
} from './lean/leanInstances.js'
import {
  CheckSupersededError,
  CheckTimeoutError,
} from './lean/openDocuments.js'
import { checkProof } from './lean/proofCheck.js'
import { beginCheck, listenForMetrics } from './proofMetrics.js'
import { isDevMode } from './utils/devMode.js'
import { sendJsonFile } from './utils/response.js'

const PORT = Number(process.env.PORT) || 8000
/** e.g. `127.0.0.1` to only accept connections from a reverse proxy on the same machine */
const HOST = process.env.HOST
const app = express()
app.use(express.json({ limit: '100kb' }))

app.post('/api/lean/start/:owner/:game', (req, res) => {
  const game = req.params.game
  const owner = req.params.owner
  const gamePath = requireGame(owner, game, res)
  if (!gamePath) return
  try {
    const instance = startInstance(gamePath, sharedGameServerMount(owner, game))
    res.status(201).json({
      id: instance.id,
      status: instance.status,
      startedAt: instance.startedAt,
    })
  } catch (error) {
    // TODO: do not expose error message, write to logs instead
    res.status(500).json({
      error: `Failed to start Lean server: ${(error as Error).message}`,
    })
  }
})

app.get('/api/lean/instances/:id', (req, res) => {
  const instance = getInstance(req.params.id)
  if (!instance) {
    res.status(404).json({ error: 'Instance not found' })
    return
  }
  res.json({
    id: instance.id,
    status: instance.status,
    startedAt: instance.startedAt.toISOString(),
    exitCode: instance.exitCode,
  } satisfies ApiLeanInstance)
})

// note: this is identical to the `/stop` below.
app.delete('/api/lean/instances/:id', (req, res) => {
  const found = stopInstance(req.params.id)
  if (!found) {
    res.status(404).json({ error: 'Instance not found' })
    return
  }
  const instance = getInstance(req.params.id)!
  res.json({ id: instance.id, status: instance.status })
})

// same as `DELETE` on `/api/lean/instances/:id`, for convenience
app.post('/api/lean/instances/:id/stop', (req, res) => {
  const found = stopInstance(req.params.id)
  if (!found) {
    res.status(404).json({ error: 'Instance not found' })
    return
  }
  const instance = getInstance(req.params.id)!
  res.json({ id: instance.id, status: instance.status })
})

app.post('/api/lean/instances/:id/keepalive', (req, res) => {
  if (!touchInstance(req.params.id)) {
    res.status(404).json({ error: 'Instance not found' })
    return
  }
  res.status(204).end()
})

app.post('/api/lean/instances/:id/check', async (req, res) => {
  const input: unknown = req.body
  if (!isProofCheckInput(input)) {
    res.status(400).json({ error: 'Invalid proof check input' })
    return
  }
  const instance = getInstance(req.params.id)
  if (!instance) {
    res.status(404).json({ error: 'Instance not found' })
    return
  }
  touchInstance(instance.id)
  const finish = beginCheck()
  let outcome: Parameters<typeof finish>[0] = 'error'
  try {
    const result = await checkProof({ ...input, instance })
    outcome = result.completed
      ? 'completed'
      : result.completedWithWarnings
        ? 'warnings'
        : 'incomplete'
    res.json(result)
  } catch (error) {
    if (error instanceof CheckSupersededError) {
      outcome = 'superseded'
      res.status(409).json({ error: error.message })
      return
    }
    if (error instanceof CheckTimeoutError) {
      outcome = 'timeout'
      res.status(504).json({ error: error.message })
      return
    }
    // TODO: do not expose error message, write to logs instead
    res
      .status(500)
      .json({ error: `Failed to check proof: ${(error as Error).message}` })
  } finally {
    finish(outcome)
    // a long check must not count as idle time
    touchInstance(instance.id)
  }
})

app.get('/api/games', async (_req, res) => {
  res.json(await listGames())
})

app.get('/api/config', async (_req, res) => {
  const { announcements, contact, impressum, privacy } = await readConfig()
  res.json({
    announcements,
    contact,
    impressum,
    privacy,
  } satisfies ApiClientConfig)
})

app.get('/api/data/:owner/:game/game', (req, res) => {
  const gamePath = requireGame(req.params.owner, req.params.game, res)
  if (!gamePath) return
  void sendJsonFile(res, gameDataFilePath(gamePath, 'game.json'))
})

app.get('/api/data/:owner/:game/inventory', (req, res) => {
  const gamePath = requireGame(req.params.owner, req.params.game, res)
  if (!gamePath) return
  void sendJsonFile(
    res,
    path.join(gamePath, '.lake', 'gamedata', 'inventory.json'),
  )
})

app.get('/api/data/:owner/:game/level/:world/:level', (req, res) => {
  const gamePath = requireGame(req.params.owner, req.params.game, res)
  if (!gamePath) return
  void sendJsonFile(
    res,
    gameDataFilePath(
      gamePath,
      `level__${req.params.world}__${req.params.level}.json`,
    ),
  )
})

app.get('/api/data/:owner/:game/doc/:kind/:name', (req, res) => {
  const gamePath = requireGame(req.params.owner, req.params.game, res)
  if (!gamePath) return
  void sendJsonFile(
    res,
    gameDataFilePath(
      gamePath,
      // the files are lowercase, e.g. `doc__tactic__rw.json`. Case-insensitive file
      // systems like macOS's would hide a wrong case, so normalize it here.
      `doc__${req.params.kind.toLowerCase()}__${req.params.name}.json`,
    ),
  )
})

app.get('/api/data/:owner/:game/images/*file', (req, res) => {
  const gamePath = requireGame(req.params.owner, req.params.game, res)
  if (!gamePath) return
  // with `root`, `sendFile` refuses paths outside the `images/` folder and only refuses
  // dotfiles below it, not the `.lake` folder in `root` itself
  const root = path.join(gamePath, '.lake', 'gamedata', 'images')
  res.sendFile(req.params.file.join('/'), { root }, err => {
    if (err && !res.headersSent) res.status(404).json({ error: 'Not found' })
  })
})

app.get('/api/i18n/:owner/:game/:lang', (req, res) => {
  const gamePath = requireGame(req.params.owner, req.params.game, res)
  if (!gamePath) return
  void sendJsonFile(res, i18nFilePath(gamePath, req.params.lang))
})

// in development, Vite serves the client
if (!isDevMode()) serveClient(app)

// Express 5 passes listen errors (e.g. `EADDRINUSE`) to this callback instead of throwing
const onListening = (error?: Error) => {
  if (error) {
    console.error(`Failed to listen on ${HOST ?? ''}:${PORT}:`, error.message)
    process.exit(1)
  }
  console.log(`Server listening on ${HOST ?? ''}:${PORT}`)
}
// without a host, Node listens on all addresses (IPv4 and IPv6)
if (HOST) app.listen(PORT, HOST, onListening)
else app.listen(PORT, onListening)
if (process.env.LEAN4GAME_METRICS === 'true') listenForMetrics()
