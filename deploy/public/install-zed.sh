#!/bin/sh
# Install the prebuilt extension without requiring a Docker client or a Rust toolchain.
set -eu
cd "$(dirname "$0")"
case $(uname -s) in
  Darwin) data="$HOME/Library/Application Support/Zed" ;;
  Linux) data="${XDG_DATA_HOME:-$HOME/.local/share}/zed" ;;
  *) echo 'Expected macOS or Linux.' >&2; exit 1 ;;
esac
extension="$data/extensions/installed/lean4game"
if [ -e "$extension" ] || [ -L "$extension" ]; then
  if [ "${1-}" = --if-missing ]; then
    echo "Keeping existing Zed extension: $extension"
    exit 0
  fi
  echo "Quit Zed and move the old extension outside installed/ first: $extension" >&2
  exit 1
fi
for file in extension.toml extension.wasm grammars/leangame.wasm languages/leangame/config.toml; do
  test -s "zed/$file" || { echo "Missing zed/$file" >&2; exit 1; }
done
if [ "${1-}" = --check ]; then exit 0; fi
mkdir -p "$(dirname "$extension")"
mkdir "$extension"
cp -R zed/. "$extension/"
echo "Installed extension in $extension. Restart Zed with lean4game on PATH."
