#!/bin/sh
set -eu
if ! command -v bun >/dev/null 2>&1 && [ ! -x "$HOME/.bun/bin/bun" ]; then
  echo 'Install Bun from https://bun.sh first.' >&2
  exit 2
fi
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
# Remove the private runtime shipped by the previous installer only.
if [ -f "$prefix/lib/lean4game/NODE-LICENSE" ]; then
  rm -f "$prefix/lib/lean4game/node" "$prefix/lib/lean4game/NODE-LICENSE"
fi
printf 'Installed lean4game and lean4game-lsp in %s/bin\n' "$prefix"
