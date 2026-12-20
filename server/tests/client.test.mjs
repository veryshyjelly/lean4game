import assert from 'node:assert/strict'
import test from 'node:test'

import { createGameClient, HttpError } from '@lean4game/shared/client'

test('CLI resource URLs respect encoding and base path', async () => {
  const client = createGameClient('https://example.org/play/', async url =>
    Response.json(url.replace('https://example.org/play/api/', '')),
  )
  const list = createGameClient('', async () => Response.json(['robo', 'nng4', 'geometry']))
  assert.deepEqual(await list.listGames(), ['geometry', 'nng4', 'robo'])
  assert.throws(() => client.getGame('a/b'))
  assert.equal(await client.getGame('b'), 'data/b/game')
  assert.equal(
    await client.getLevel('b', 'A #', 1),
    'data/b/level/A%20%23/1',
  )
  assert.equal(
    await client.getDoc('b', 'tactic', 'rw?'),
    'data/b/doc/tactic/rw%3F',
  )
  assert.throws(() => client.getGame('../b'))
})

test('missing resources retain the HTTP status for UI error handling', async () => {
  const client = createGameClient(
    '',
    async () => new Response(null, { status: 404 }),
  )
  await assert.rejects(
    client.getGame('b'),
    error => error instanceof HttpError && error.status === 404,
  )
})
