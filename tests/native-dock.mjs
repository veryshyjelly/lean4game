// Exercise the compiled application in a real pseudo-terminal, not line mode.
import assert from 'node:assert/strict'
import {spawn} from 'node:child_process'
import {once} from 'node:events'
const child = spawn('script', ['-qefc','stty cols 46 rows 20; exec lean4game','/dev/null'], {env:{...process.env,TERM:'xterm-256color'}})
let output=''
child.stdout.setEncoding('utf8').on('data', chunk => {output+=chunk})
child.stderr.pipe(process.stderr)
const end=once(child,'exit')
async function expect(pattern) {
  const deadline = Date.now()+15000
  while (!pattern.test(output)) {
    assert.ok(child.exitCode===null && Date.now()<deadline,`Expected ${pattern}: ${JSON.stringify(output.slice(-800))}`)
    await new Promise(resolve=>setTimeout(resolve,20))
  }
  output=''
}
try {
  await expect(/⊢ x \+ z = y \+ z/)
  child.stdin.write('2')
  await expect(/Search/)
  child.stdin.write('/reducible')
  await expect(/afterwards/)
  child.stdin.write('\r\r') // Accept the filter, then open the matching document.
  await expect(/rewrite/) // Full rw documentation, not the excerpt or a partial footer redraw.
  child.stdin.write('3')
  await expect(/WORLD/)
  child.stdin.write('?')
  await expect(/Retry/)
  child.stdin.write('q')
  const timer=setTimeout(()=>child.kill(),5000)
  assert.equal((await end)[0],0)
  clearTimeout(timer)
  assert.ok(output.includes('\x1b[?1049l'),'did not leave alternate screen')
  console.log('Interactive native dock restored terminal after keyboard navigation')
} finally { child.kill() }
