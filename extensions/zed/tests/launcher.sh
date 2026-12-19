#!/bin/sh
# Exercise the PATH adapter without starting a nested Docker daemon.
set -eu
mkdir -p '/tmp/proof folder/.lean4game' /repo/.lean4game
touch '/tmp/proof folder/.lean4game/manifest.json' /repo/.lean4game/manifest.json
cat >/tmp/docker <<'SH'
#!/bin/sh
set -eu
[ "$PWD" = /repo ]
[ "$#" = 11 ]
[ "$1 $2 $3 $4 $5 $6 $7" = 'compose -f /repo/compose.yaml run --rm -T -v' ]
[ "$8" = '/tmp/proof folder:/app/proofs' ]
[ "$9 ${10}" = 'companion lsp' ]
[ "${11}" = '/tmp/proof folder' ]
SH
chmod +x /tmp/docker
export PATH="/tmp:/repo/extensions/zed/bin:$PATH"
cd /tmp
lean4game-lsp '/tmp/proof folder'
if lean4game-lsp /repo || lean4game-lsp /tmp; then exit 1; fi
