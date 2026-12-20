import assert from 'node:assert/strict'
import {spawn} from 'node:child_process'
import {once} from 'node:events'
import {readFileSync, writeFileSync} from 'node:fs'
import {pathToFileURL} from 'node:url'
import {createMessageConnection, StreamMessageReader, StreamMessageWriter} from 'vscode-jsonrpc/node'
const path='HelloWorld/01_proof_api_fixture.leangame'
const uri=pathToFileURL(path).href
const textDocument={uri,version:1,languageId:'leangame',text:'rw [g]\nrw [h]'}
const editor=spawn('lean4game',['lsp',process.cwd()],{stdio:['pipe','pipe','inherit']})
const rpc=createMessageConnection(new StreamMessageReader(editor.stdout),new StreamMessageWriter(editor.stdin))
const timeout=setTimeout(()=>{editor.kill();process.exit(1)},25000)
let terminal
const results=[]
const progress=()=>JSON.parse(readFileSync('.lean4game/progress.json')).data.HelloWorld[1]
const until=async fn=>{while(!fn())await new Promise(resolve=>setTimeout(resolve,15))}
try {
  rpc.onNotification('textDocument/publishDiagnostics',params=>results.push(params))
  rpc.onNotification('window/showMessage',params=>assert.fail(params.message))
  rpc.listen()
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
  const done=once(terminal,'exit');terminal.stdin.end('quit\n');assert.equal((await done)[0],0)
  await rpc.sendRequest('shutdown');const exit=once(editor,'exit');await rpc.sendNotification('exit');editor.stdin.end();assert.equal((await exit)[0],0)
  console.log('Native editor and terminal share a worker; previews, completion, diagnostics and saves passed')
} finally {clearTimeout(timeout);terminal?.kill();rpc.dispose();editor.kill()}
