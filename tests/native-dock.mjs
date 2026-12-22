// Exercise the compiled application in a real pseudo-terminal, not line mode.
import assert from 'node:assert/strict'
import {spawn} from 'node:child_process'
import {once} from 'node:events'
const child = spawn('script', ['-qefc','stty cols 46 rows 20; exec lean4game tui HelloWorld/01_proof_api_fixture.leangame','/dev/null'], {env:{...process.env,TERM:'xterm-256color'}})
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
// SGR mouse reports use one-based terminal cells. Click the text, not the key.
function clickFooter(column) {
  child.stdin.write(`\x1b[<0;${column};20M\x1b[<0;${column};20m`)
}
try {
  // Ratatui can reuse the e in Help when it repaints Next. Wait for the
  // completed level, then verify the button by actually clicking it.
  await expect(/Completed/)
  clickFooter(7) // Next
  await expect(/⊢ x \+ z = y \+ z/)
  clickFooter(19) // Help
  await expect(/Retry/)
  clickFooter(8) // Back
  await expect(/Help/)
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
  console.log('Interactive native dock restored terminal after mouse and keyboard navigation')
} finally { child.kill() }
