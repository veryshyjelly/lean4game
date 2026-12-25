#!/usr/bin/env bash
set -euo pipefail
repo=veryshyjelly/lean4game
[[ $GITHUB_REPOSITORY == "$repo" && $GITHUB_EVENT_NAME == push && $GITHUB_REF == refs/heads/main ]]
[[ $(git rev-parse HEAD) == "$GITHUB_SHA" ]]
case ${2:?expected architecture} in
  arm64) suffix= ;;
  amd64) suffix=-amd64 ;;
  *) exit 2 ;;
esac
revision=$GITHUB_SHA$suffix
latest=latest$suffix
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
    # docker push can emit Docker schema 2, which OCI-only mirrors reject.
    # Select OCI before recording the digest; consumers must never rewrite it.
    [[ $(docker image inspect --format '{{.Architecture}}' lean4game:player) == "$2" ]]
    [[ $CACHE_REF == "docker.io/$repo:cache$suffix" ]]
    target="docker://docker.io/$repo:$revision"
    skopeo copy --format oci --digestfile "$RUNNER_TEMP/player.digest" \
      docker-daemon:lean4game:player "$target"
    digest=$(cat "$RUNNER_TEMP/player.digest")
    [[ $digest =~ ^sha256:[0-9a-f]{64}$ && $(public_digest "$revision") == "$digest" ]]
    skopeo inspect --no-creds --raw "docker://docker.io/$repo@$digest" | \
      jq -e '.mediaType == "application/vnd.oci.image.manifest.v1+json"'
    echo "${2}_digest=$digest" >> "$GITHUB_OUTPUT"
    skopeo copy --preserve-digests "oci:$RUNNER_TEMP/cache:latest" "docker://$CACHE_REF"
    ;;
  latest)
    [[ $DIGEST =~ ^sha256:[0-9a-f]{64}$ && $(public_digest "$revision") == "$DIGEST" ]]
    [[ $(gh api "repos/$repo/commits/main" --jq .sha) == "$GITHUB_SHA" ]] || exit 0
    # Copy the exact manifest, not an index wrapping a single-platform image.
    docker buildx imagetools create --prefer-index=false -t "$repo:$latest" "$repo@$DIGEST"
    [[ $(public_digest "$latest") == "$DIGEST" ]]
    echo "Public $2 player image: \`$repo@$DIGEST\`" >> "$GITHUB_STEP_SUMMARY"
    if [[ $2 == arm64 ]]; then HUB_TOKEN="$HUB_TOKEN" python3 .github/ci/hub.py readme; fi
    ;;
  *) exit 2 ;;
esac
