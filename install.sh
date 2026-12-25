#!/bin/sh
# Build just the client from a checkout. The server and game catalog are not needed.
set -eu
cd "$(dirname "$0")"
case "$#:${1-}" in
  0:) zed=no ;;
  1:--zed) zed=yes ;;
  *) echo 'Usage: ./install.sh [--zed]' >&2; exit 2 ;;
esac

case "$(uname -s):$(uname -m)" in
  Darwin:arm64)
    set -- --platform linux/arm64 --target archive-darwin --secret id=iconv,src=cli/package/iconv.tbd
    archive=lean4game-darwin-arm64.tar.gz ;;
  Linux:aarch64|Linux:arm64|Linux:x86_64|Linux:amd64)
    getconf GNU_LIBC_VERSION >/dev/null 2>&1 || { echo 'Linux requires glibc.' >&2; exit 1; }
    case $(uname -m) in
      aarch64|arm64) arch=arm64 ;;
      *) arch=amd64 ;;
    esac
    set -- --platform "linux/$arch" --target archive
    archive=lean4game.tar.gz ;;
  *) echo 'Use Apple Silicon or x86-64/ARM64 Linux with glibc.' >&2; exit 1 ;;
esac
command -v docker >/dev/null || { echo 'Install Docker and start it first.' >&2; exit 1; }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
trap 'exit 1' HUP INT TERM

docker build "$@" --output "type=local,dest=$out" .
tar -xzf "$out/$archive" -C "$out"
if [ "$zed" = yes ]; then
  docker build --output "type=local,dest=$out/zed" zed
  cp deploy/public/install-zed.sh "$out/"
  sh "$out/install-zed.sh" --check
fi
sh "$out/install.sh"
if [ "$zed" = yes ]; then sh "$out/install-zed.sh"; fi
