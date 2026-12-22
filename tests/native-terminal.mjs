// The terminal and control commands must work under a one-session server cap.
import assert from 'node:assert/strict'
import {spawn,execFileSync} from 'node:child_process'
import {writeFileSync, readFileSync} from 'node:fs'
import {once} from 'node:events'
import {createInterface} from 'node:readline'
const proof='HelloWorld/01_proof_api_fixture.leangame'
const input=readFileSync(proof,'utf8')
const child=spawn('lean4game',['tui',proof],{stdio:['pipe','pipe','inherit']})
const lines=createInterface({input:child.stdout})[Symbol.asyncIterator]()
async function until(pattern) {
  for(;;){const {value,done}=await lines.next();assert.ok(!done,`Expected ${pattern}`);if(pattern.test(value))return}
}
const timeout=setTimeout(()=>child.kill(),20000)
try {
  await until(/^Completed$/)
  // 'reducible' occurs only in the authored documentation of rw.
  child.stdin.write('inventory reducible\n')
  await until(/^tactic  rw$/)
  child.stdin.write('inventory m + n\n')
  await until(/^theorem  Nat\.add_comm$/)
  execFileSync('lean4game',['send','map'])
  await until(/HelloWorld · 2/)
  writeFileSync(proof,'rw [g]\n')
  await until(/⊢ x \+ x = 4/)
  writeFileSync(proof,input)
  await until(/^Completed$/)
  execFileSync('lean4game',['focus','HelloWorld/02_second_proof_fixture.leangame'])
  await until(/HelloWorld · Level 2/)
  const exit=once(child,'exit');child.stdin.end('quit\n');assert.equal((await exit)[0],0)
  console.log('Native terminal edit, map, focus and shutdown passed')
} finally {clearTimeout(timeout);child.kill()}
