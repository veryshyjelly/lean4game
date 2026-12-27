import assert from 'node:assert/strict'
import {spawn, execFile} from 'node:child_process'
import {createServer, request} from 'node:http'
import {promisify} from 'node:util'
import {once} from 'node:events'
import {readFileSync, writeFileSync} from 'node:fs'
import {pathToFileURL} from 'node:url'
const path='HelloWorld/01_proof_api_fixture.leangame'
const uri=pathToFileURL(path).href
const textDocument={uri,version:1,languageId:'leangame',text:'rw [g]\nrw [h]'}
let version = textDocument.version
// Zed opens the whole library; existing single-game worktrees still work.
const editorRoot = process.argv.includes('--editor-first') ? '..' : process.cwd()
const editor=spawn('lean4game',['lsp',editorRoot],{stdio:['pipe','pipe','inherit']})
// Keep the client independent of the implementation and of npm. LSP lengths are bytes.
let buffer = Buffer.alloc(0), serial = 0, refreshes = 0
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
    else if (msg.method === 'lean4game/proofState') states.push(msg.params)
    else if (msg.method === 'window/showMessage') assert.fail(msg.params.message)
    else if (msg.method === 'workspace/semanticTokens/refresh') {
      refreshes++
      send({id:msg.id,result:null})
    } else if (pending.has(msg.id)) {
      const req = pending.get(msg.id); pending.delete(msg.id)
      if (msg.error) req.reject(new Error(msg.error.message)); else req.resolve(msg.result)
    }
  }
})
const timeout=setTimeout(()=>{editor.kill();terminal?.kill();process.exit(1)},40000)
let terminal
const results=[], states=[]
const progress=()=>JSON.parse(readFileSync('.lean4game/progress.json')).data.HelloWorld[1]
const until=async fn=>{while(!fn())await new Promise(resolve=>setTimeout(resolve,15))}
const cli=(...args)=>promisify(execFile)('lean4game',args,{timeout:10000})
// A second origin backed by the same real Lean fixture. Record the actual routes
// so serving stale results from the original session cannot pass this test.
async function switchServer() {
  const calls=[]
  let stall = false, stalled = false, cancelled = false
  const relay=createServer((req,res)=>{
    calls.push(req.url)
    if(req.url.startsWith('/offline/')) { res.writeHead(503).end(); return }
    if (stall && req.url.endsWith('/check')) {
      // Leave the response body open. The next edit must cancel this preview
      // rather than queue behind it or discard the warm session.
      stall = false
      req.resume()
      res.on('close', () => { cancelled = true })
      res.writeHead(200, {'Content-Type':'application/json'}).write('{')
      stalled = true
      return
    }
    const forward=request({host:'127.0.0.1',port:8000,path:req.url,method:req.method,headers:req.headers},up=>{
      res.writeHead(up.statusCode,up.headers);up.pipe(res)
    })
    forward.on('error',()=>res.writeHead(502).end())
    req.pipe(forward)
  })
  relay.listen(0,'127.0.0.1'); await once(relay,'listening')
  const url=`http://127.0.0.1:${relay.address().port}`
  const open=()=>cli('open','testgame','--no-editor')
  const manifest=()=>readFileSync('.lean4game/manifest.json','utf8')
  const proof=readFileSync(path), save=readFileSync('.lean4game/progress.json')
  try {
    await cli('config','--server',url)
    await open()
    await until(()=>calls.some(p=>p.endsWith('/check')))
    assert.equal(JSON.parse(manifest()).server,url)
    assert.ok(calls.includes('/api/lean/start/testgame'))
    assert.ok(calls.includes('/api/data/testgame/level/HelloWorld/1'))
    await until(()=>refreshes >= 3)
    const change = text => rpc.sendNotification('textDocument/didChange', {
      textDocument:{uri,version:++version},contentChanges:[{text}],
    })
    stall = true
    change('exact h.')
    await until(()=>stalled)
    const stale = rpc.sendRequest('textDocument/completion', {
      textDocument:{uri},position:{line:0,character:8},context:{triggerKind:2,triggerCharacter:'.'},
    })
    change('latestTactic')
    assert.deepEqual(await stale, [], 'a superseded field request must not block edits')
    await until(()=>cancelled && results.some(r=>r.version===version && r.diagnostics.length))
    assert.equal(calls.filter(p=>p.endsWith('/check')).length, 3)
    assert.equal(calls.filter(p=>p.endsWith('/start/testgame')).length, 1)
    change(textDocument.text)
    await until(()=>results.filter(r=>r.version===version).length >= 2)
    const working=manifest()
    await assert.rejects(cli('open','testgame','--server',url+'/offline','--no-editor'),/503/)
    assert.equal(manifest(),working)
    const previous = refreshes
    await cli('open','testgame','--server','http://127.0.0.1:8000','--no-editor')
    // Refresh clears the old document; the following refresh has live tactics.
    await until(()=>refreshes >= previous + 2)
    assert.ok(calls.some(p=>p.endsWith('/stop')))
    assert.equal(JSON.parse(manifest()).server,'http://127.0.0.1:8000')
    assert.deepEqual(readFileSync(path),proof)
    assert.deepEqual(readFileSync('.lean4game/progress.json'),save)
    console.log('Live server switch, failed switch, fresh Lean session and unchanged proof/save passed')
  } finally {
    relay.close()
    await cli('config','--server','http://127.0.0.1:8000')
  }
}
try {
  const aliases = process.argv.includes('--editor-first')
  const {capabilities}=await rpc.sendRequest('initialize',{capabilities:{
    textDocument:{completion:{completionItem:{snippetSupport:true}}},
    workspace:{semanticTokens:{refreshSupport:true}},
    window: {showDocument:{support:aliases}},
    experimental: aliases ? {lean4gameSpaceAliases:true, lean4gameProof:true} : undefined,
  }})
  if (!aliases) assert.equal(capabilities.experimental, undefined)
  assert.equal(capabilities.documentHighlightProvider, true)
  assert.deepEqual(capabilities.semanticTokensProvider,{legend:{tokenTypes:['function'],tokenModifiers:[]},full:true})
  const tokens=()=>rpc.sendRequest('textDocument/semanticTokens/full',{textDocument:{uri}})
  assert.equal(capabilities.textDocumentSync.change,1)
  await rpc.sendNotification('initialized',{})
  await rpc.sendNotification('textDocument/didOpen',{textDocument})
  await until(()=>results.some(r=>r.version===1) && refreshes===1)
  assert.deepEqual((await tokens()).data,[0,0,2,0,0,1,0,2,0,0])
  assert.equal(progress().completed,false)
  if (aliases) {
    assert.equal(capabilities.experimental.lean4gameProof,true)
    const goal = version => rpc.sendRequest('lean4game/goal', {
      textDocument:{uri,version},position:{line:1,character:0},
    })
    assert.deepEqual(await goal(1), {version:1,target:'x + x = 4'})
    assert.equal(await goal(0), null, 'stale document version')
    const state = states.at(-1)
    assert.equal(state.uri,uri)
    assert.equal(state.version,1)
    assert.equal(state.solved,true)
    assert.equal(state.remaining,0)
    assert.equal(state.unsaved,true)
    const rows = await rpc.sendRequest('lean4game/levels', {textDocument:{uri,version}})
    assert.deepEqual(rows.map(r => [r.current, r.completed, r.locked]), [[true,false,false],[false,false,true]])
    const navigate = (target, v = version) => rpc.sendRequest('lean4game/navigate', {textDocument:{uri,version:v},target})
    await assert.rejects(navigate(rows[1]), /Level is locked/)
    await assert.rejects(navigate({path:'../other.leangame'}), /Unknown level/)
    await assert.rejects(navigate(rows[0], 0), /Proof changed/)
  } else assert.deepEqual(states, [])
  terminal=spawn('lean4game',[],{stdio:['pipe','pipe','inherit']})
  let log='';terminal.stdout.on('data',b=>log+=b)
  await until(()=>log.includes('Unsaved preview')&&log.includes('Completed'))
  const doctor = JSON.parse((await cli('doctor','--offline','--json')).stdout)
  assert.equal(doctor.ok, true)
  assert.match(doctor.checks.find(c=>c.name==='session').detail, /Editor and dock connected/)
  assert.equal(progress().completed,false)
  if(process.argv.includes('--editor-first')) {
    log=''
    await switchServer()
    await until(()=>log.includes('Unsaved preview')&&log.includes('Completed'))
    assert.equal(progress().completed,false)
  }
  const items=await rpc.sendRequest('textDocument/completion',{textDocument:{uri},position:{line:1,character:0}})
  assert.ok(items.some(i=>i.label==='h'))
  const action=await rpc.sendRequest('textDocument/codeAction',{textDocument:{uri},context:{}})
  assert.match(action[0].edit.documentChanges[0].edits[0].newText,/^-- Level 1/)
  writeFileSync(path,textDocument.text+'\n')
  await rpc.sendNotification('textDocument/didChange',{textDocument:{uri,version:++version},contentChanges:[{text:textDocument.text+'\n'}]})
  await rpc.sendNotification('textDocument/didSave',{textDocument:{uri}})
  await until(()=>progress().completed)
  await rpc.sendNotification('textDocument/didChange',{textDocument:{uri,version:++version},contentChanges:[{text:'-- Test\n\ninvalidTactic'}]})
  assert.deepEqual((await tokens()).data,[]) // Current buffer, not the last saved proof.
  await until(()=>results.some(r=>r.version===version && r.diagnostics.length))
  assert.equal(results.find(r=>r.version===version && r.diagnostics.length).diagnostics[0].range.start.line,2)
  // Simulate Zed: punctuation only requests completions for advertised triggers.
  const triggers = capabilities.completionProvider.triggerCharacters
  async function typeSymbol(text) {
    const triggerCharacter = text.at(-1)
    assert.ok(triggers.includes(triggerCharacter), `Missing trigger ${triggerCharacter}`)
    await rpc.sendNotification('textDocument/didChange', {
      textDocument:{uri,version:++version},contentChanges:[{text}],
    })
    return rpc.sendRequest('textDocument/completion', {
      textDocument:{uri},position:{line:0,character:text.length},
      context:{triggerKind:2,triggerCharacter},
    })
  }
  assert.deepEqual(await typeSymbol('x <'), [])
  // Request immediately on typing the dot, before the live check catches up.
  // A namespace remains local and a focus bullet is not a receiver.
  assert.deepEqual(await typeSymbol('.'), [])
  assert.ok((await typeSymbol('Nat.')).some(i=>i.label==='add_comm'))
  if (aliases) {
    const field = async (expr, typed = '', rewrite = false) => {
      const head = (rewrite ? '  rw [← ' : '  exact ') + expr + '.'
      const text = `-- Question\n\n  have 𝕏 : (x = 2 ∧ y = 4) ∧ x = 2 := ⟨⟨h,g⟩,h⟩\n${head}${typed}${rewrite ? ']' : ''}`
      rpc.sendNotification('textDocument/didChange', {
        textDocument:{uri,version:++version},contentChanges:[{text}],
      })
      const request = () => rpc.sendRequest('textDocument/completion', {
        textDocument:{uri},position:{line:3,character:head.length + typed.length},
        context:typed ? {triggerKind:1} : {triggerKind:2,triggerCharacter:'.'},
      })
      const edits = await request()
      assert.deepEqual(await request(), edits, 'checked and pending completions agree')
      for (const item of edits) assert.deepEqual(item.textEdit, {newText:item.label,range:{
        start:{line:3,character:head.length},end:{line:3,character:head.length + typed.length},
      }})
      return edits.map(i=>i.label)
    }
    assert.deepEqual(await field('𝕏'), ['left','right'])
    assert.deepEqual(await field('𝕏.left','ri'), ['right'])
    assert.deepEqual(await field('𝕏.1'), ['left','right'])
    assert.deepEqual(await field('𝕏.left.right','sy',true), ['symm'])
    assert.deepEqual(await field('𝕏.left.right','sy'), ['symm'])
    assert.deepEqual(await field('(Nat.add_comm x y)','sy'), ['symm'])
    assert.deepEqual(await field('h','le'), [])
    console.log('Live field completions, partial edits and applied theorems passed')
  }
  const prefix = 'exact 𝕏 '
  for (const [alias, value] of [['\\', null], ['\\<', '⟨'], ['\\<>', '⟨$0⟩'],
      ['\\<=', '≤'], ['\\<-', '←'], ['\\<->', '↔'], ['\\->', '→']]) {
    const text = prefix + alias
    const {items, isIncomplete} = await typeSymbol(text)
    assert.ok(isIncomplete && items.length > 0)
    if (!value) continue
    assert.equal(items[0].filterText, alias)
    assert.deepEqual(items[0].textEdit, {newText:value, range:{
      start:{line:0,character:prefix.length}, end:{line:0,character:text.length},
    }})
  }
  assert.equal(capabilities.documentOnTypeFormattingProvider.firstTriggerCharacter, ' ')
  assert.ok(!triggers.includes(' ')) // Space must not accept arbitrary menu suggestions.
  const formatSpace = async (input, ch = ' ') => {
    const text = `-- Example\n${prefix}${input} rest`
    await rpc.sendNotification('textDocument/didChange', {
      textDocument:{uri,version:++version},contentChanges:[{text}],
    })
    return rpc.sendRequest('textDocument/onTypeFormatting', {
      textDocument:{uri}, position:{line:1,character:prefix.length + input.length + 1},
      ch, options:{tabSize:2,insertSpaces:true},
    })
  }
  for (const [input, symbol] of [['\\N', 'ℕ'], ['\\<', '⟨'], ['\\<=', '≤'], ['\\<>', '⟨⟩']]) {
    if (aliases) assert.equal(capabilities.experimental.lean4gameSpaceAliases[input.slice(1)], symbol)
    assert.deepEqual(await formatSpace(input), [{newText:symbol, range:{
      start:{line:1,character:prefix.length}, end:{line:1,character:prefix.length + input.length},
    }}])
  }
  for (const input of ['rw', '\\foral', '\\unknown']) assert.deepEqual(await formatSpace(input), [])
  assert.deepEqual(await formatSpace('\\N', '\n'), [])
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
    // A failing proof term inside `have` must be visible in both clients,
    // even when the following tactic closes the outer goal.
    const level2 = 'HelloWorld/02_second_proof_fixture.leangame'
    await cli('focus',level2)
    await until(() => log.includes('HelloWorld · Level 2'))
    const nested = pathToFileURL(level2).href
    const proof = tactic => `-- Nested proof\n\nhave g : x + z = y + z := by\n  ${tactic}\nexact g`
    log = ''
    await rpc.sendNotification('textDocument/didOpen', {textDocument:{
      uri:nested,version:1,languageId:'leangame',text:proof('exact h'),
    }})
    const error = () => results.find(r => r.uri === nested && r.version === 1 && r.diagnostics.length)
    await until(() => error() && log.includes('Incomplete'))
    const diagnostic = error().diagnostics[0]
    assert.equal(diagnostic.severity, 1)
    assert.deepEqual(diagnostic.range.start, {line:3,character:2})
    assert.match(diagnostic.message, /Type mismatch/)
    assert.match(log, /02_second_proof_fixture\.leangame:4:3: Type mismatch/)
    // A valid rewrite in the last, unfinished `by` is work in progress. The
    // editor should clear the squiggle and the terminal should show its result.
    const draft = 'have g : x + z = z + y := by\n  rw [h]\n-- next step\n-- exact g'
    log = ''
    await rpc.sendNotification('textDocument/didChange', {
      textDocument:{uri:nested,version:2},contentChanges:[{text:draft}],
    })
    const updates = () => results.filter(r => r.uri === nested && r.version === 2)
    await until(() => log.includes('Incomplete') && updates().length >= 2)
    assert.deepEqual(updates().at(-1).diagnostics, [])
    assert.match(log, /⊢ y \+ z = z \+ y/)
    assert.doesNotMatch(log, /unsolved goals/)
    // Switching open buffers must restore the unsaved revision, not the file on disk.
    const focus = uri => rpc.sendNotification('lean4game/didFocus', {textDocument:{uri}})
    log = ''
    focus(uri)
    await until(() => log.includes('HelloWorld · Level 1'))
    log = ''
    focus(nested)
    await until(() => log.includes('⊢ y + z = z + y'))
    assert.match(log, /Unsaved preview/)
    log = ''
    await rpc.sendNotification('textDocument/didChange', {
      textDocument:{uri:nested,version:3},contentChanges:[{text:proof('rw [h]')}],
    })
    await until(() => log.includes('Completed') && results.some(r =>
      r.uri === nested && r.version === 3 && !r.diagnostics.length))
    // A completed proof still has distinct nested contexts. Attach a real dock
    // *after* the first highlight, as when Zed starts up before the terminal.
    const text = '-- Q\n\n  have g : x + z = y + z := by\n    have p : x = y := by\n      exact h\n\n    rw [p]\n  exact g\n'
    log = ''
    await rpc.sendNotification('textDocument/didChange', {
      textDocument:{uri:nested,version:4},contentChanges:[{text}],
    })
    await until(() => log.includes('Completed') && results.filter(r => r.uri === nested && r.version === 4 && !r.diagnostics.length).length === 2)
    const move = async (line,character) => {
      assert.deepEqual(await rpc.sendRequest('textDocument/documentHighlight', {
        textDocument:{uri:nested},position:{line,character},
      }), [])
    }
    const local = await rpc.sendRequest('textDocument/hover', {
      textDocument:{uri:nested},position:{line:6,character:8},
    })
    assert.equal(local.contents.value, 'p : x = y')
    await closeTerminal()
    await move(4,6)
    const count = async () => (await (await fetch('http://127.0.0.1:9091/metrics')).text())
      .match(/^lean4game_check_duration_seconds_count (\d+)$/m)[1]
    const before = await count()
    terminal = spawn('script',['-qefc','stty cols 68 rows 32; exec lean4game','/dev/null'],
      {env:{...process.env,TERM:'xterm-256color'}})
    log = ''
    terminal.stdout.setEncoding('utf8').on('data', chunk => {log+=chunk})
    const expectPanel = async (...parts) => {
      const deadline = Date.now()+4000
      await until(() => {
        assert.ok(Date.now()<deadline, `Expected ${parts}: ${JSON.stringify(log.slice(-1000))}`)
        return parts.every(p => log.includes(p))
      })
      log = ''
    }
    await expectPanel('exact h','⊢ x = y')
    focus(nested) // Returning from the same proof's dock must not recheck.
    log = ''
    terminal.stdin.write('P')
    await expectPanel('PINNED')
    await move(6,5)
    await expectPanel('rw [p]')
    terminal.stdin.write('o')
    await expectPanel('PROOF OUTLINE')
    await move(8,0)
    await expectPanel('Inspect tactics')
    assert.equal(await count(), before, 'cursor inspection rechecked the proof')
    log = ''
    await cli('focus',path)
    const exit=once(terminal,'exit')
    terminal.stdin.write('q')
    assert.equal((await exit)[0],0)
    await closeEditor()
  }
  console.log('Native editor and terminal share a worker; previews, completion, diagnostics and saves passed')
} finally {clearTimeout(timeout);terminal?.kill();editor.kill()}
