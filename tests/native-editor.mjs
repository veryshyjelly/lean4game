import assert from 'node:assert/strict'
import {spawn} from 'node:child_process'
import {once} from 'node:events'
import {readFileSync, writeFileSync} from 'node:fs'
import {pathToFileURL} from 'node:url'
const path='HelloWorld/01_proof_api_fixture.leangame'
const uri=pathToFileURL(path).href
const textDocument={uri,version:1,languageId:'leangame',text:'rw [g]\nrw [h]'}
const editor=spawn('lean4game',['lsp',process.cwd()],{stdio:['pipe','pipe','inherit']})
// Keep the client independent of the implementation and of npm. LSP lengths are bytes.
let buffer = Buffer.alloc(0), serial = 0
const pending = new Map()
function send(message) {
  const body = JSON.stringify({jsonrpc:'2.0', ...message})
  editor.stdin.write(`Content-Length: ${Buffer.byteLength(body)}\r\n\r\n${body}`)
}
const rpc = {
  sendRequest(method, params) {
    const id = ++serial
    return new Promise((resolve, reject) => {
      pending.set(id, {resolve, reject}); send({method, params, id})
    })
  },
  sendNotification(method, params) { send({method, params}) },
}
editor.stdout.on('data', bytes => {
  buffer = Buffer.concat([buffer, bytes])
  for (;;) {
    const i = buffer.indexOf('\r\n\r\n')
    if (i < 0) return
    const size = Number(/Content-Length: (\d+)/i.exec(buffer.toString('ascii', 0, i))[1])
    const end = i + 4 + size
    if (buffer.length < end) return
    const msg = JSON.parse(buffer.toString('utf8', i + 4, end))
    buffer = buffer.subarray(end)
    if (msg.method === 'textDocument/publishDiagnostics') results.push(msg.params)
    else if (msg.method === 'window/showMessage') assert.fail(msg.params.message)
    else if (pending.has(msg.id)) {
      const req = pending.get(msg.id); pending.delete(msg.id)
      if (msg.error) req.reject(new Error(msg.error.message)); else req.resolve(msg.result)
    }
  }
})
const timeout=setTimeout(()=>{editor.kill();process.exit(1)},25000)
let terminal
const results=[]
const progress=()=>JSON.parse(readFileSync('.lean4game/progress.json')).data.HelloWorld[1]
const until=async fn=>{while(!fn())await new Promise(resolve=>setTimeout(resolve,15))}
try {
  const {capabilities}=await rpc.sendRequest('initialize',{capabilities:{}})
  assert.equal(capabilities.textDocumentSync.change,1)
  await rpc.sendNotification('initialized',{})
  await rpc.sendNotification('textDocument/didOpen',{textDocument})
  await until(()=>results.some(r=>r.version===1))
  assert.equal(progress().completed,false)
  terminal=spawn('lean4game',[],{stdio:['pipe','pipe','inherit']})
  let log='';terminal.stdout.on('data',b=>log+=b)
  await until(()=>log.includes('Unsaved preview')&&log.includes('Completed'))
  const items=await rpc.sendRequest('textDocument/completion',{textDocument:{uri},position:{line:1,character:0}})
  assert.ok(items.some(i=>i.label==='h'))
  const action=await rpc.sendRequest('textDocument/codeAction',{textDocument:{uri},context:{}})
  assert.match(action[0].edit.documentChanges[0].edits[0].newText,/^-- Level 1/)
  writeFileSync(path,textDocument.text+'\n')
  await rpc.sendNotification('textDocument/didChange',{textDocument:{uri,version:2},contentChanges:[{text:textDocument.text+'\n'}]})
  await rpc.sendNotification('textDocument/didSave',{textDocument:{uri}})
  await until(()=>progress().completed)
  await rpc.sendNotification('textDocument/didChange',{textDocument:{uri,version:3},contentChanges:[{text:'-- Test\n\ninvalidTactic'}]})
  await until(()=>results.some(r=>r.version===3 && r.diagnostics.length))
  assert.equal(results.find(r=>r.version===3 && r.diagnostics.length).diagnostics[0].range.start.line,2)
  const closeEditor = async () => {
    await rpc.sendRequest('shutdown')
    const exit = once(editor, 'exit')
    rpc.sendNotification('exit')
    editor.stdin.end()
    assert.equal((await exit)[0], 0)
  }
  const closeTerminal = async () => {
    const done = once(terminal,'exit')
    terminal.stdin.end('quit\n')
    assert.equal((await done)[0], 0)
  }
  if (process.argv.includes('--editor-first')) {
    log = ''
    await closeEditor()
    // Closing the first client must restore the saved proof to the terminal.
    await until(() => log.includes('Completed'))
    await closeTerminal()
  } else {
    await closeTerminal()
    await closeEditor()
  }
  console.log('Native editor and terminal share a worker; previews, completion, diagnostics and saves passed')
} finally {clearTimeout(timeout);terminal?.kill();editor.kill()}
