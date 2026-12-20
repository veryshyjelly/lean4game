#!/bin/sh
# Test a local self-contained ARM64 image. No host runtime or writable game volume.
set -eu
image=${1:?Usage: catalog/check.sh IMAGE}
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
helper=$(docker create node:26-trixie-slim)
trap 'docker rm "$helper" >/dev/null; rm -rf "$dir"' EXIT
docker cp "$helper:/usr/local/bin/node" "$dir/node"
docker run --rm --init --network none --read-only --cap-drop ALL \
  --security-opt no-new-privileges --security-opt seccomp=unconfined --tmpfs /tmp \
  -v "$dir/node:/test/node:ro" -v "$PWD/catalog/runtime.mjs:/test/runtime.mjs:ro" \
  "$image" /test/node /test/runtime.mjs --standalone
