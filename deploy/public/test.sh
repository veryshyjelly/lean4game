#!/bin/sh
# Offline, in a disposable ARM64 Linux container with the player kit mounted read-only.
set -eu
export HOME=$(mktemp -d) XDG_DATA_HOME='/tmp/Zed Data'
export PATH="$HOME/.local/bin:$PATH"
cd /opt/lean4game
sh install.sh
lean4game config | grep -F 'http://127.0.0.1:8000'
test ! -d "$XDG_DATA_HOME"
lean4game config --server https://example.org
sh install.sh --zed
lean4game config | grep -F 'https://example.org'
extension="$XDG_DATA_HOME/zed/extensions/installed/lean4game"
cmp zed/extension.wasm "$extension/extension.wasm"
cmp zed/grammars/leangame.wasm "$extension/grammars/leangame.wasm"
if sh install.sh --zed; then exit 1; fi
# Check the Darwin Mach-O magic and arm64 CPU type; Linux can't run this binary.
tar xzf lean4game-darwin-arm64.tar.gz -C "$HOME" lean4game
test "$(od -An -tx1 -N8 "$HOME/lean4game" | tr -d ' ')" = cffaedfe0c000001
tar tzf source.tar.gz > "$HOME/files"
grep -qx lean4game/server/src/main.rs "$HOME/files"
grep -qx lean4game/games/nng4/LICENSE "$HOME/files"
