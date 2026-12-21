#!/bin/sh
# Only temporary files are writable inside Docker.
set -eu
cd "$(dirname "$0")/.."
run() {
  docker run --rm --network none --read-only --user "$(id -u):$(id -g)" \
    -v "$PWD:/src:ro" -w /src "$@"
}
case ${1:-} in
  --check)
    run --tmpfs /tmp --tmpfs /out node:26-trixie-slim sh -ec 'node catalog/sync.mjs --check && node catalog/test.mjs'
    ;;
  '')
    out=$(mktemp -d)
    trap 'rm -rf "$out"' EXIT
    run -v "$out:/out" node:26-trixie-slim node catalog/sync.mjs
    cp "$out/Dockerfile" Dockerfile
    cp "$out/README.md" catalog/README.md
    ;;
  *) echo 'Usage: catalog/sync.sh [--check]' >&2; exit 2 ;;
esac
