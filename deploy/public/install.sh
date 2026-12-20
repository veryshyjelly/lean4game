#!/bin/sh
# Run on the player's machine, not inside the server container.
set -eu
cd "$(dirname "$0")"
case "$#:${1-}" in
  0:|1:--zed) ;;
  *) echo 'Usage: sh install.sh [--zed]' >&2; exit 2 ;;
esac
case "$(uname -s):$(uname -m)" in
  Darwin:arm64)
    archive=lean4game-darwin-arm64.tar.gz
    data="$HOME/Library/Application Support/Zed" ;;
  Linux:aarch64|Linux:arm64)
    archive=lean4game.tar.gz
    data="${XDG_DATA_HOME:-$HOME/.local/share}/zed" ;;
  *) echo 'Requires Apple Silicon (native terminal) or ARM64 Linux with glibc.' >&2; exit 1 ;;
esac
extension="$data/extensions/installed/lean4game"
if [ "$#" = 1 ]; then
  if [ -e "$extension" ] || [ -L "$extension" ]; then
    echo "Quit Zed and move the old extension outside installed/ first: $extension" >&2
    exit 1
  fi
  for file in extension.toml extension.wasm grammars/leangame.wasm languages/leangame/config.toml; do
    test -s "zed/$file" || { echo "Missing zed/$file" >&2; exit 1; }
  done
fi
package=$(mktemp -d)
trap 'rm -rf "$package"' EXIT
tar -xzf "$archive" -C "$package"
sh "$package/install.sh"
if [ "$#" = 1 ]; then
  mkdir -p "$(dirname "$extension")"
  mkdir "$extension"
  cp -R zed/. "$extension/"
  echo "Installed extension in $extension. Restart Zed with lean4game on PATH."
fi
