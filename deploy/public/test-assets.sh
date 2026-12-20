#!/bin/sh
# Verify the downloads with no source tree, network or preinstalled player.
set -eu
export HOME=$(mktemp -d)
export PATH="$HOME/.local/bin:$PATH"
cd /assets
sha256sum -c SHA256SUMS
mkdir "$HOME/cli" "$HOME/extension" "$HOME/bundle"
tar -xzf lean4game-linux-arm64.tar.gz -C "$HOME/cli"
sh "$HOME/cli/install.sh"
lean4game --version
tar -xzf lean4game-zed.tar.gz -C "$HOME/extension"
sh "$HOME/extension/install-zed.sh"
tar -xzf lean4game-kit.tar.gz -C "$HOME/bundle"
HOME="$HOME/fresh" sh "$HOME/bundle/install.sh" --zed
cmp "$HOME/.local/bin/lean4game" "$HOME/fresh/.local/bin/lean4game"
file=.local/share/zed/extensions/installed/lean4game/extension.wasm
cmp "$HOME/$file" "$HOME/fresh/$file"
