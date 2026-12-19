#!/bin/sh
# Exercise the PATH adapter without starting a nested Docker daemon.
set -eu
mkdir -p '/tmp/proof folder/.lean4game' /repo/.lean4game
touch '/tmp/proof folder/.lean4game/manifest.json' /repo/.lean4game/manifest.json
cat >/tmp/docker <<'SH'
#!/bin/sh
set -eu
[ "$PWD" = /repo ]

[ "$1 $2 $3 $4 $5 $6 $7" = 'compose -f /repo/compose.yaml run --rm -T -v' ]
[ "$8" = '/tmp/proof folder:/app/proofs' ]
[ "$9" = companion ]
case "${10}" in
  lsp) [ "$#" = 11 ] && [ "${11}" = '/tmp/proof folder' ] ;;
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
