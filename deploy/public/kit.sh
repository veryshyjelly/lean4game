#!/usr/bin/env bash
# Assemble on ARM64, or restore the same tested assets on either Linux runner.
set -euo pipefail
kit=${1:?expected a new directory outside the checkout}
mkdir "$kit"
revision=$(git rev-parse HEAD)
release=build-${revision:0:12}
linux() {
  docker build --platform "linux/$1" --target archive --build-arg LEAN4GAME_RELEASE="$release" \
    --output "type=local,dest=$kit" .
  mv "$kit/lean4game.tar.gz" "$kit/lean4game-linux-$1.tar.gz"
}
if [[ ${2:-} == --from-assets ]]; then
  (cd "$(dirname "$kit")/assets" && sha256sum -c SHA256SUMS && tar xzf lean4game-kit.tar.gz -C ../kit)
else
  # CI supplies the native x86 runner's archive. Local builds can use emulation.
  if [[ $# == 2 ]]; then
    cp "$2" "$kit/lean4game-linux-amd64.tar.gz"
  else
    linux amd64
  fi
  linux arm64
  docker build --target archive-darwin --build-arg LEAN4GAME_RELEASE="$release" \
    --secret id=iconv,src=cli/package/iconv.tbd --output "type=local,dest=$kit" .
  docker build --output "type=local,dest=$kit/zed" zed
  cp deploy/public/install.sh deploy/public/install-zed.sh README.md LICENSE "$kit/"
fi
sed "s/@REVISION@/$revision/g" deploy/public/setup.sh > "$kit/setup.sh"
# Ship corresponding source and notices without Git history, local files or CI credentials.
git archive --format=tar.gz --prefix=lean4game/ HEAD -- \
  Dockerfile .dockerignore Cargo.toml Cargo.lock LICENSE licenses README.md install.sh \
  cli shared zed lean games catalog server/Cargo.toml server/src server/scripts/bubblewrap.sh \
  deploy/docker/config.json deploy/public/Dockerfile deploy/public/setup.sh deploy/public/install.sh deploy/public/install-zed.sh deploy/public/kit.sh > "$kit/source.tar.gz"

# BuildKit local outputs can have owner-only directories. The server runs as player.
chmod -R a+rX "$kit"
