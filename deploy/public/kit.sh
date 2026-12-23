#!/usr/bin/env bash
# Run from the repository root on an ARM64 Docker builder. Never export the checkout.
set -euo pipefail
kit=${1:?expected a new directory outside the checkout}
mkdir "$kit"
docker build --target archive --output "type=local,dest=$kit" .
mv "$kit/lean4game.tar.gz" "$kit/lean4game-linux-arm64.tar.gz"
docker build --target archive-darwin --secret id=iconv,src=cli/package/iconv.tbd \
  --output "type=local,dest=$kit" .
docker build --output "type=local,dest=$kit/zed" zed
cp deploy/public/setup.sh deploy/public/install.sh deploy/public/install-zed.sh README.md LICENSE "$kit/"
# Ship corresponding source and notices without Git history, local files or CI credentials.
git archive --format=tar.gz --prefix=lean4game/ HEAD -- \
  Dockerfile .dockerignore Cargo.toml Cargo.lock LICENSE licenses README.md \
  cli shared zed lean games catalog server/Cargo.toml server/src server/scripts/bubblewrap.sh \
  deploy/docker/config.json deploy/public/Dockerfile deploy/public/setup.sh deploy/public/install.sh deploy/public/install-zed.sh deploy/public/kit.sh > "$kit/source.tar.gz"

# BuildKit local outputs can have owner-only directories. The server runs as player.
chmod -R a+rX "$kit"
