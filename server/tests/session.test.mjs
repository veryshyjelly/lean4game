import assert from 'node:assert/strict'
import test from 'node:test'

import { createGameClient } from '@lean4game/shared/client'

const proof = {
  world: 'HelloWorld',
  level: 1,
  difficulty: 2,
  inventory: [],
  tactics: [],
}
const status = code => new Response(null, { status: code })

async function fixture(handle) {
  const calls = []
  let starts = 0
  const client = createGameClient('', async (url, options) => {
    assert.equal(options.method, 'POST')
    if (url === '/api/lean/start/a/b')
      return Response.json({ id: String(++starts) })
    const action = url.replace('/api/lean/instances/', '')
    calls.push(action)
    return handle(action, options)
  })
  const session = await client.openSession('a/b')
  return { session, calls }
}

test('check and keepalive share one restart and close the replacement once', async () => {
  const { session, calls } = await fixture((action, options) => {
    if (action.startsWith('1/')) return status(404)
    if (action === '2/check') {
      assert.deepEqual(JSON.parse(options.body), proof)
      return Response.json({ completed: true })
    }
    return status(204)
  })
  const [result] = await Promise.all([
    session.check(proof),
    session.keepAlive(),
  ])
  assert.equal(result.completed, true)
  assert.equal(session.id, '2')
  assert.equal(session.key, '1')
  await Promise.all([session.close(), session.close()])
  await assert.rejects(session.check(proof), { status: 409 })
  assert.deepEqual(calls, [
    '1/check',
    '1/keepalive',
    '2/check',
    '2/keepalive',
    '2/stop',
  ])
})

for (const code of [404, 409, 504]) {
  test(`check ${code} retries only an expired instance and only once`, async () => {
    const { session, calls } = await fixture(() => status(code))
    await assert.rejects(session.check(proof), { status: code })
    assert.deepEqual(calls, code === 404 ? ['1/check', '2/check'] : ['1/check'])
  })
}

for (const code of [200, 404]) {
  test(`stale ${code} cannot complete a newer level or restart Lean`, async () => {
    const pending = Promise.withResolvers()
    const { session, calls } = await fixture((_, options) =>
      JSON.parse(options.body).level === 1
        ? pending.promise
        : Response.json({ completed: false }),
    )
    const old = session.check(proof)
    const result = await session.check({ ...proof, level: 2 })
    assert.equal(result.completed, false)
    pending.resolve(Response.json({ completed: true }, { status: code }))
    await assert.rejects(old, { status: 409 })
    assert.deepEqual(calls, ['1/check', '1/check'])
  })
}

test('closing during recovery stops the replacement without replaying a proof', async () => {
  const started = Promise.withResolvers()
  const next = Promise.withResolvers()
  const calls = []
  const client = createGameClient('', async url => {
    calls.push(url)
    if (calls.length === 1) return Response.json({ id: 'old' })
    if (calls.length === 3) {
      started.resolve()
      return next.promise
    }
    return status(404)
  })
  const session = await client.openSession('a/b')
  const check = session.check(proof)
  await started.promise
  const closing = session.close()
  next.resolve(Response.json({ id: 'new' }))
  await closing
  await assert.rejects(check, { status: 409 })
  assert.equal(calls.length, 4)
  assert.equal(calls.at(-1), '/api/lean/instances/new/stop')
})
