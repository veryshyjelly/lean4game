#!/bin/sh
# Run on the player's machine, not inside the server container.
set -eu
cd "$(dirname "$0")"
case "$#:${1-}" in
  0:) ;;
  1:--zed) sh install-zed.sh --check ;;
  *) echo 'Usage: sh install.sh [--zed]' >&2; exit 2 ;;
esac
case "$(uname -s):$(uname -m)" in
  Darwin:arm64) archive=lean4game-darwin-arm64.tar.gz ;;
  Linux:aarch64|Linux:arm64) archive=lean4game-linux-arm64.tar.gz ;;
  Linux:x86_64|Linux:amd64) archive=lean4game-linux-amd64.tar.gz ;;
  *) echo 'Requires Apple Silicon (native terminal) or ARM64 or x86-64 Linux with glibc.' >&2; exit 1 ;;
esac
if [ "$(uname -s)" = Linux ]; then
  getconf GNU_LIBC_VERSION >/dev/null 2>&1 || { echo 'Linux requires glibc.' >&2; exit 1; }
fi
package=$(mktemp -d)
trap 'rm -rf "$package"' EXIT
tar -xzf "$archive" -C "$package"
sh "$package/install.sh"
if [ "$#" = 1 ]; then sh install-zed.sh; fi
