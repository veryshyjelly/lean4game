#!/usr/bin/env bash
set -euo pipefail
python3 -c 'import sys; sys.path.insert(0, ".github/ci"); import hub; hub.quick_start()'
mkdir -p "$RUNNER_TEMP/player"
bash deploy/public/kit.sh "$RUNNER_TEMP/player/kit" "$@"
if [[ ${1:-} != --from-assets ]]; then bash deploy/public/assets.sh "$RUNNER_TEMP/player"; fi
docker run --rm --network none --read-only --tmpfs /tmp:exec \
  -e EXPECTED_VERSION="build-$(git rev-parse HEAD | cut -c1-12)" -v "$RUNNER_TEMP/player/assets:/assets:ro" \
  -v "$PWD/install.sh:/checkout/install.sh:ro" \
  -v "$PWD/deploy/public/install-zed.sh:/checkout/deploy/public/install-zed.sh:ro" \
  -v "$PWD/deploy/public/test-assets.sh:/test.sh:ro" debian:bookworm-slim sh /test.sh
docker run --rm --network none --read-only --tmpfs /tmp:exec \
  -v "$RUNNER_TEMP/player/kit:/opt/lean4game:ro" \
  -v "$PWD/deploy/public/test.sh:/test.sh:ro" debian:bookworm-slim sh /test.sh
docker run --rm --network none --read-only --tmpfs /tmp:exec \
  -v "$RUNNER_TEMP/player/kit:/opt/lean4game:ro" \
  -e EXPECTED_REVISION="$(git rev-parse HEAD)" \
  -v "$PWD/deploy/public/test-setup.sh:/test.sh:ro" node:26-trixie-slim sh /test.sh
