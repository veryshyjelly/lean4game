#!/usr/bin/env bash
set -euo pipefail
repo=veryshyjelly/lean4game
[[ $GITHUB_REPOSITORY == "$repo" && $GITHUB_EVENT_NAME == workflow_run && $GITHUB_REF == refs/heads/main ]]
[[ $(git rev-parse HEAD) == "$GITHUB_SHA" ]]
python3 deploy/public/hub.py prepare
export -n HUB_TOKEN
trap 'docker logout docker.io' EXIT
printf '%s' "$HUB_TOKEN" | docker login docker.io -u veryshyjelly --password-stdin
# Publish only the final runtime and installed kit, never intermediate build layers.
docker tag lean4game:player "$repo:$GITHUB_SHA"
docker push "$repo:$GITHUB_SHA"
# No Docker config: validate that players can resolve the exact image anonymously.
public_digest() {
  skopeo inspect --no-creds --no-tags --format '{{.Digest}}' "docker://$repo:$1"
}
digest=$(public_digest "$GITHUB_SHA")
[[ $digest =~ ^sha256:[0-9a-f]{64}$ ]]
[[ $(gh api "repos/$repo/commits/main" --jq .sha) == "$GITHUB_SHA" ]] || exit 0
docker tag lean4game:player "$repo:latest"
docker push "$repo:latest"
[[ $(public_digest latest) == "$digest" ]]
echo "Public player image: \`$repo@$digest\`" >> "$GITHUB_STEP_SUMMARY"
# The GitHub repository is private. Mirror the standalone section, not relative links.
HUB_TOKEN="$HUB_TOKEN" python3 deploy/public/hub.py readme
