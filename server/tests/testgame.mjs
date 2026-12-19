import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import test from 'node:test'
import { setTimeout as delay } from 'node:timers/promises'

import { createGameClient } from '@lean4game/shared/client'
import {
  earnsCompletion,
  levelRewards,
  mergeInventory,
} from '@lean4game/shared/progress'
import { parseGameProgress } from '@lean4game/shared/saves'

import proof from '../../cypress/fixtures/proof.json' with { type: 'json' }

// Only in the checks image with the compiled TestGame, not quick-checks.
test('headless TestGame matches the browser proof, hints and save', async t => {
  const server = spawn(process.execPath, ['server/dist/index.js'], {
    env: {
      ...process.env,
      HOST: '127.0.0.1',
      PORT: '8000',
      NODE_ENV: 'development',
      LEAN4GAME_TEST_GAME: 'true',
    },
    stdio: 'inherit',
  })
  t.after(async () => {
    if (server.kill()) await once(server, 'exit')
  })
  const client = createGameClient('http://127.0.0.1:8000')
  for (let i = 0; i < 100; i++) {
    assert.equal(server.exitCode, null)
    if (await client.listGames().catch(() => false)) break
    await delay(50)
  }
  const game = 'test/testgame'
  const { world, level, tactics } = proof
  const data = await client.getLevel(game, world, level)
  const session = await client.openSession(game)
  try {
    await session.keepAlive()
    const result = await session.check({
      world,
      level,
      tactics,
      difficulty: 2,
      inventory: [],
      hovers: true,
    })
    assert.equal(earnsCompletion(result, true), true)
    assert.deepEqual(
      result.steps.map(step => step.tactic),
      ['', ...tactics],
    )
    assert.deepEqual(
      result.steps.flatMap(step => step.goals.map(goal => goal.type)),
      proof.goals,
    )
    assert.equal(result.steps[0].goals[0].hints[0].text, proof.hint)
    const inventory = mergeInventory([], levelRewards(data))
    const { progress } = parseGameProgress(
      JSON.stringify({
        inventory,
        data: {
          [world]: { [level]: { proof: tactics, completed: result.completed } },
        },
      }),
    )
    assert.equal(progress.data[world][level].completed, true)
    for (const name of proof.rewards)
      assert.ok(progress.inventory.includes(name))
  } finally {
    await session.close()
  }
})
