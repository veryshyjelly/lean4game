#!/bin/sh
# Exercise the PATH adapter without starting a nested Docker daemon.
set -eu
mkdir -p '/tmp/proof folder/.lean4game' /repo/.lean4game
touch '/tmp/proof folder/.lean4game/manifest.json' /repo/.lean4game/manifest.json
cat >/tmp/docker <<'SH'
#!/bin/sh
set -eu
[ "$PWD" = /repo ]
if [ "${8-}" = ls ]; then
  [ "$7 $9 ${10}" = 'companion --server https://games.example' ]
  echo owner/game
  exit
fi
if [ "${10-}" = open ]; then
  [ "$8" = '/tmp/Proof Library/game:/app/proofs' ]
  [ "${11} ${12} ${13} ${14}" = 'game --server https://games.example --print-path' ]
  mkdir -p '/tmp/Proof Library/game/Start'
  touch '/tmp/Proof Library/game/Start/01.leangame'
  echo Start/01.leangame
  exit
fi

[ "$1 $2 $3 $4 $5 $6 $7" = 'compose -f /repo/compose.yaml run --rm -T -v' ]
[ "$8" = '/tmp/proof folder:/app/proofs' ]
[ "$9" = companion ]
case "${10}" in
  lsp) [ "$#" = 11 ] && [ "${11}" = '/tmp/proof folder' ] ;;
  send) [ "$#" = 11 ] && [ "${11}" = 'inventory' ] ;;
  tui) [ "$#" = 10 ] ;;
  focus) [ "$#" = 11 ] && [ "${11}" = 'World/01.leangame' ] ;;
  *) exit 1 ;;
esac
SH
chmod +x /tmp/docker
export PATH="/tmp:/repo/extensions/zed/bin:$PATH"
cd /tmp
lean4game-lsp '/tmp/proof folder'
if lean4game-lsp /repo || lean4game-lsp /tmp; then exit 1; fi

mkdir '/tmp/proof folder/World'
cd '/tmp/proof folder/World'
lean4game
lean4game focus World/01.leangame
lean4game send inventory

export XDG_CONFIG_HOME=/tmp/settings
cd /tmp
lean4game config | grep -F "Server:    https://lean4game.veryshyjelly.in"
lean4game configure --workspace '/tmp/Proof Library' --server https://games.example
lean4game config | grep -F '/tmp/Proof Library'
lean4game ls | grep owner/game
cat >/tmp/zed <<'SH'
#!/bin/sh
set -eu
[ "$1" = '/tmp/Proof Library/game' ]
[ "$2" = '/tmp/Proof Library/game/Start/01.leangame' ]
touch /tmp/opened
SH
chmod +x /tmp/zed
lean4game open game
[ -f /tmp/opened ]
if lean4game open ../escape || lean4game open . || lean4game open 'bad id'; then exit 1; fi
lean4game config --workspace /repo/unsafe
if lean4game open game || [ -d /repo/unsafe ]; then exit 1; fi
