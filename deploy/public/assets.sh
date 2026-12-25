#!/bin/sh
# Split the same tested Docker kit into standalone GitHub Release downloads.
set -eu
cd "${1:?expected player directory}"
mkdir assets
set -- lean4game-darwin-arm64.tar.gz lean4game-linux-arm64.tar.gz lean4game-linux-amd64.tar.gz
for archive do cp "kit/$archive" assets/; done
tar -C kit -czf assets/lean4game-zed.tar.gz LICENSE install-zed.sh zed
tar -C kit -czf assets/lean4game-kit.tar.gz LICENSE README.md install.sh install-zed.sh \
  "$@" zed
cd assets
sha256sum lean4game-*.tar.gz > SHA256SUMS
