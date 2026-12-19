import assert from 'node:assert/strict'
import test from 'node:test'

import { createGameClient, HttpError } from '@lean4game/shared/client'

test('browser and headless resource URLs share encoding and base path', async () => {
  const client = createGameClient('https://example.org/play/', async url =>
    Response.json(url.replace('https://example.org/play/api/', '')),
  )
  assert.equal(await client.listGames(), 'games')
  assert.equal(await client.getGame('g/a/b'), 'data/a/b/game')
  assert.equal(
    await client.getLevel('a/b', 'A #', 1),
    'data/a/b/level/A%20%23/1',
  )
  assert.equal(await client.getInventory('a/b'), 'data/a/b/inventory')
  assert.equal(
    await client.getDoc('a/b', 'tactic', 'rw?'),
    'data/a/b/doc/tactic/rw%3F',
  )
  assert.equal(await client.getTranslations('g/a/b', 'de'), 'i18n/a/b/de')
  assert.throws(() => client.getGame('../b'))
})

test('missing resources retain the HTTP status for UI error handling', async () => {
  const client = createGameClient(
    '',
    async () => new Response(null, { status: 404 }),
  )
  await assert.rejects(
    client.getGame('a/b'),
    error => error instanceof HttpError && error.status === 404,
  )
})
