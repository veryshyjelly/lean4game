#!/bin/sh
set -eu
cd "$(dirname "$0")"
prefix=${PREFIX:-"$HOME/.local"}
# Check CPU and OS before replacing a working installation.
./lean4game --version
mkdir -p "$prefix/bin"
tmp=$(mktemp "$prefix/bin/.lean4game.XXXXXXXX")
trap 'rm -f "$tmp"' EXIT
cp lean4game "$tmp"
chmod 755 "$tmp"
mv -f "$tmp" "$prefix/bin/lean4game"
# Old Zed extensions invoke this name; both entry points are the same binary.
ln -sfn lean4game "$prefix/bin/lean4game-lsp"
# Ship the matching runtime without activating it or editing init.lua.
runtime=$prefix/share/lean4game/nvim
mkdir -p "$runtime"
cp -R nvim/. "$runtime/"
printf 'Installed lean4game in %s/bin\n' "$prefix"
