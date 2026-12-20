// Exercise a native worker, including lifetime rules, using the reference proof.
import assert from 'node:assert/strict'
import proof from './fixtures/proof.json' with {type:'json'}
const endpoint = 'http://127.0.0.1:8000/api/lean/'
const post = (path,body) => fetch(endpoint+path, {method:'POST', headers: {'Content-Type':'application/json'},body: JSON.stringify(body)})
const start = async () => {
  const r = await post('start/testgame')
  assert.equal(r.status,201)
  const {id} = await r.json()
  assert.ok(id)
  return (path, data) => post(`instances/${id}/${path}`,data)

}
const {world,level,tactics} = proof
const check = {world,level,tactics,difficulty:2,inventory:[],hovers:true}
const session = await start()
assert.equal((await post('start/testgame')).status,503)
assert.equal((await session('keepalive')).status,204)
assert.equal((await session('check',{...check,level:0})).status,400)
const partial = await (await session('check',{...check,tactics:tactics.slice(0,1)})).json()
assert.equal(partial.completed,false)
assert.equal(partial.steps[0].goals[0].hints[0].text, proof.hint)
const full = await (await session('check',check)).json()
assert.equal(full.completed,true)
assert.deepEqual(full.steps.flatMap(s=>s.goals.map(g=>g.type)),proof.goals)
assert.deepEqual(await (await session('check',check)).json(),full)
assert.equal((await session('stop')).status,200)
for (const action of ['check','keepalive','stop']) assert.equal((await session(action,check)).status,404)
const pending = await start()
const first = pending('check',check)
assert.equal((await pending('stop')).status,200)
assert.equal((await first).status,404)
console.log('Session cap, diagnostics, warm updates, reuse and retirement passed')
const stats = await (await fetch('http://127.0.0.1:9091/metrics')).text()
assert.match(stats, /^lean4game_checks_active 0$/m)
assert.match(stats, /^lean4game_checks_total\{result="completed"\} 2$/m)
assert.match(stats, /^lean4game_checks_total\{result="incomplete"\} 1$/m)
assert.match(stats, /^lean4game_check_duration_seconds_count [3-4]$/m)
