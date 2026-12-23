#!/usr/bin/env bash
set -euo pipefail
python3 -c 'import sys; sys.path.insert(0, ".github/ci"); import hub; hub.quick_start()'
mkdir "$RUNNER_TEMP/player"
bash deploy/public/kit.sh "$RUNNER_TEMP/player/kit"
bash deploy/public/assets.sh "$RUNNER_TEMP/player"
docker run --rm --network none --read-only --tmpfs /tmp:exec \
  -v "$RUNNER_TEMP/player/assets:/assets:ro" \
  -v "$PWD/deploy/public/test-assets.sh:/test.sh:ro" debian:bookworm-slim sh /test.sh
docker run --rm --network none --read-only --tmpfs /tmp:exec \
  -v "$RUNNER_TEMP/player/kit:/opt/lean4game:ro" \
  -v "$PWD/deploy/public/test.sh:/test.sh:ro" debian:bookworm-slim sh /test.sh
docker run --rm --network none --read-only --tmpfs /tmp:exec \
  -v "$RUNNER_TEMP/player/kit:/opt/lean4game:ro" \
  -v "$PWD/deploy/public/test-setup.sh:/test.sh:ro" node:26-trixie-slim sh /test.sh
