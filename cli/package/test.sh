#!/bin/sh
# Isolated build stage: no checkout, Docker socket, global Node or network.
set -eu
export HOME=/tmp/user
mkdir -p "$HOME/.local/lib/lean4game"
touch "$HOME/.local/lib/lean4game/node" "$HOME/.local/lib/lean4game/NODE-LICENSE"
sh /package/install.sh
test ! -e "$HOME/.local/lib/lean4game/node"
mkdir -p "$HOME/.bun/bin"
ln -s "$(command -v bun)" "$HOME/.bun/bin/bun"
export PATH="$HOME/.local/bin:/usr/bin:/bin"
cd /tmp
lean4game --help
runtime=$HOME/.bun/bin/bun
"$runtime" - <<'JS' &
import { createServer } from 'node:http'
import { writeFileSync } from 'node:fs'
const server = createServer((req, res) => {
  const path = req.url
  const body = path.endsWith('/games') ? ['game']
    : path === '/api/data/game/game' ? {worldSize:{Start:1}}
    : path.includes('/level/') ? {descrFormat:'example : True := by', tactics:[], theorems:[], definitions:[]}
    : path.endsWith('/check') ? {completed:true,steps:[{goals:[],diagnostics:[]}]}
    : {id:'test'}
  res.end(JSON.stringify(body))
}).listen(0,'127.0.0.1',()=>writeFileSync('port',String(server.address().port)))
JS
pid=$!
trap 'kill "$pid"' EXIT
for i in $(seq 1 50); do [ ! -s port ] || break; sleep .1; done
lean4game config --workspace '/tmp/Proof Library' --server "http://127.0.0.1:$(cat port)"
test "$(lean4game ls)" = game
mkdir -p '/tmp/Proof Library/unrelated'
touch '/tmp/Proof Library/unrelated/keep'
if lean4game open unrelated --no-editor; then exit 1; fi
if lean4game open ../escape; then exit 1; fi
if lean4game open 'Sample Game' --no-editor; then exit 1; fi
lean4game open game --no-editor
cd '/tmp/Proof Library/game/Start'
echo rfl >>01.leangame
lean4game check Start/01.leangame
lean4game open game --no-editor
grep rfl 01.leangame
"$runtime" - <<'JS'
import { spawn } from 'node:child_process'
import { resolve } from 'node:path'
import assert from 'node:assert/strict'
const child = spawn('lean4game-lsp',[resolve('..')],{stdio:['pipe','pipe','inherit'], timeout:5000})
function send(method,id) {
  const body=JSON.stringify({jsonrpc:'2.0',method,params:{},id})
  child.stdin.write(`Content-Length: ${body.length}\r\n\r\n${body}`)
}
let output=''
child.stdout.on('data',data=>{
  output+=data
  if(output.includes('"id":2')) send('exit')
  else if(output.includes('completionProvider')) send('shutdown',2)
})
send('initialize',1)
child.on('exit',code=>{assert.equal(code,0);assert.match(output,/lean4game.next/)})
JS
# Drive a real PTY; the second client must reach the same workspace socket.
mkfifo /tmp/keys
exec 3<>/tmp/keys
TERM=xterm-256color NO_COLOR=1 script -qec 'stty rows 25 cols 70; exec lean4game' /dev/null </tmp/keys >/tmp/dock &
dock=$!
wait_for() {
  for i in $(seq 1 60); do
    if grep -Fq "$1" /tmp/dock; then return; fi
    sleep .05
  done
  tail -c 1200 /tmp/dock >&2
  exit 1
}
wait_for '[1 Chat]'
printf 2 >&3
wait_for '[2 Inventory]'
lean4game send map
wait_for '[3 Map]'
printf q >&3
wait "$dock"
