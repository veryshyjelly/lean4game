// Opt-in Linux/Docker profile, not a timing assertion. See doc/development.md.
import assert from 'node:assert/strict'
import {spawn} from 'node:child_process'
import {readdirSync, readFileSync} from 'node:fs'
import {setTimeout as sleep} from 'node:timers/promises'
import proof from './fixtures/proof.json' with {type:'json'}

const edits = Number(process.argv[2] ?? 500)
assert.ok(Number.isSafeInteger(edits) && edits > 0, 'Expected a positive edit count')
// Each swap on x + x leaves the same theorem but adds a real tactic snapshot.
// Reserve the last two of the 512 replay frames for the original fixture.
const swaps = Number(process.argv[3] ?? 0)
assert.ok(Number.isInteger(swaps) && swaps >= 0 && swaps <= 510, 'Expected 0 to 510 prefix rewrites')
const prefix = [...Array(swaps).fill('rw [Nat.add_comm]'), 'rw [g]']
const endpoint = 'http://127.0.0.1:8000/api/'
const api = async (path, body) => {
  const res = await fetch(endpoint + 'lean/' + path, {
    method:'POST', headers:{'Content-Type':'application/json'}, body:JSON.stringify(body),
  })
  // A failed check can retire the session. Don't mask that failure on cleanup.
  if (res.status === 404 && path.endsWith('/stop')) return
  assert.ok(res.ok, `${path}: ${res.status}`)
  return res.json()
}
function workerPid() {
  const workers = readdirSync('/proc').filter(pid => {
    if (!/^\d+$/.test(pid)) return false
    try {
      const args = readFileSync(`/proc/${pid}/cmdline`, 'utf8').split('\0')
      return args[1] === '--worker' && args.some(arg => arg.includes('/testgame/'))
    } catch (e) {
      if (e.code !== 'ENOENT') throw e
      return false // A short-lived process exited during the scan.
    }
  })
  assert.equal(workers.length, 1, 'Expected one TestGame file worker')
  return workers[0]
}
function sample(pid, edit, times) {
  const mem = readFileSync(`/proc/${pid}/smaps_rollup`, 'utf8')
  const mib = key => (Number(mem.match(new RegExp(`^${key}:\\s+(\\d+) kB`, 'm'))[1])/1024).toFixed(1)
  times.sort((a,b) => a-b)
  const percentile = p => times[Math.ceil(times.length*p)-1]?.toFixed(2) ?? ''
  console.log([edit,pid,mib('Rss'),mib('Pss'),mib('Anonymous'),percentile(.5),percentile(.95)].join(','))
}

const server = spawn('lean4game-server', [], {
  stdio:['ignore',2,2], env:{...process.env, LEAN4GAME_TEST_GAME:'true',
    NODE_ENV:'development', HOST:'127.0.0.1', PORT:'8000', LEAN_MAX_SESSIONS:'1'},
})
try {
  for (let i=0; i<100; i++) {
    assert.equal(server.exitCode, null, 'Server exited')
    if (await fetch(endpoint+'games').then(r=>r.ok, ()=>false)) break
    await sleep(50)
  }
  const {id} = await api('start/testgame')
  const session = `instances/${id}`
  try {
    const check = async i => {
      const solved = i%2 === 0
      // Change the real suffix (including a failed rewrite) and give each
      // document unique text, while keeping the earlier proof unchanged.
      const tactics = [...prefix, `rw [${solved?'h':'g'}] -- edit ${i}`]
      const start = performance.now()
      const p = await api(`${session}/check`, {
        world:'HelloWorld', level:1, difficulty:2, inventory:[], trace:true, tactics,
      })
      const elapsed = performance.now()-start
      assert.equal(p.completed, solved)
      assert.equal(p.steps.length, tactics.length + 1)
      assert.equal(p.trace?.frames.length, tactics.length)
      // A faster run that skipped the repeated authored hint is not comparable.
      for (let j=0; j<=swaps; j++) assert.equal(p.steps[j].goals[0].hints[0]?.text, proof.hint)
      return elapsed
    }
    for (let i=-50; i<0; i++) await check(i)
    const pid = workerPid()
    console.log('edit,worker_pid,rss_mib,pss_mib,anon_mib,p50_ms,p95_ms')
    const times = []
    sample(pid, 0, times)
    for (let i=1; i<=edits; i++) {
      times.push(await check(i))
      if (i%50 === 0 || i === edits) {
        sample(pid, i, times)
        times.length = 0
      }
    }
    assert.equal(workerPid(), pid, 'Worker restarted during profiling')
  } finally {
    await api(`${session}/stop`)
  }
} finally {
  server.kill()
}
