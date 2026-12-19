#!/bin/sh
set -eu
cd "$(dirname "$0")"
prefix=${PREFIX:-"$HOME/.local"}
mkdir -p "$prefix/bin" "$prefix/lib/lean4game"
for file in lib/lean4game/* bin/*; do
  target=$prefix/$file
  tmp=$(mktemp "$target.XXXXXX")
  cp "$file" "$tmp"
  if [ -x "$file" ]; then chmod 755 "$tmp"; else chmod 644 "$tmp"; fi
  mv -f "$tmp" "$target"
done
printf 'Installed lean4game and lean4game-lsp in %s/bin\n' "$prefix"
