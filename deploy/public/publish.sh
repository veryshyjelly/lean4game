#!/usr/bin/env bash
set -euo pipefail
repo=veryshyjelly/lean4game
[[ $GITHUB_REPOSITORY == "$repo" && $GITHUB_EVENT_NAME == push && $GITHUB_REF == refs/heads/main ]]
[[ $(git rev-parse HEAD) == "$GITHUB_SHA" ]]
# Check public access independently of the credentials used for pushes.
public_digest() {
  skopeo inspect --no-creds --no-tags --format '{{.Digest}}' "docker://$repo:$1"
}
trap 'docker logout docker.io' EXIT
python3 .github/ci/hub.py prepare
export -n HUB_TOKEN
printf '%s' "$HUB_TOKEN" | docker login docker.io -u veryshyjelly --password-stdin
case ${1:?expected revision or latest} in
  revision)
    docker tag lean4game:player "$repo:$GITHUB_SHA"
    docker push "$repo:$GITHUB_SHA" | tee "$RUNNER_TEMP/push.log"
    digest=$(public_digest "$GITHUB_SHA")
    [[ $digest =~ ^sha256:[0-9a-f]{64}$ ]]
    grep -Fq "digest: $digest" "$RUNNER_TEMP/push.log"
    echo "digest=$digest" >> "$GITHUB_OUTPUT"
    skopeo copy --preserve-digests "oci:$RUNNER_TEMP/cache:latest" "docker://$CACHE_REF"
    ;;
  latest)
    [[ $DIGEST =~ ^sha256:[0-9a-f]{64}$ && $(public_digest "$GITHUB_SHA") == "$DIGEST" ]]
    [[ $(gh api "repos/$repo/commits/main" --jq .sha) == "$GITHUB_SHA" ]] || exit 0
    # Copy the exact manifest, not an index wrapping a single-platform image.
    docker buildx imagetools create --prefer-index=false -t "$repo:latest" "$repo@$DIGEST"
    [[ $(public_digest latest) == "$DIGEST" ]]
    echo "Public player image: \`$repo@$DIGEST\`" >> "$GITHUB_STEP_SUMMARY"
    HUB_TOKEN="$HUB_TOKEN" python3 .github/ci/hub.py readme
    ;;
  *) exit 2 ;;
esac
