#!/bin/sh
# Split the same tested Docker kit into standalone GitHub Release downloads.
set -eu
cd "${1:?expected player directory}"
mkdir assets
cp kit/lean4game-*-arm64.tar.gz assets/
tar -C kit -czf assets/lean4game-zed.tar.gz LICENSE install-zed.sh zed
tar -C kit -czf assets/lean4game-kit.tar.gz LICENSE README.md install.sh install-zed.sh \
  lean4game-darwin-arm64.tar.gz lean4game-linux-arm64.tar.gz zed
cd assets
sha256sum lean4game-*.tar.gz > SHA256SUMS
