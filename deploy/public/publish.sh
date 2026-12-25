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
    case ${2:?expected architecture} in
      arm64) suffix= ;;
      amd64) suffix=-amd64 ;;
      *) exit 2 ;;
    esac
    revision=$GITHUB_SHA-$2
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
    # The upstream jobs checked each native image. Only reference their exact
    # digests, even if a staging tag changes while we assemble the index.
    [[ $ARM_DIGEST =~ ^sha256:[0-9a-f]{64}$ && $AMD_DIGEST =~ ^sha256:[0-9a-f]{64}$ ]]
    [[ $ARM_DIGEST != "$AMD_DIGEST" ]]
    [[ $(public_digest "$GITHUB_SHA-arm64") == "$ARM_DIGEST" ]]
    [[ $(public_digest "$GITHUB_SHA-amd64") == "$AMD_DIGEST" ]]
    docker buildx imagetools create -t "$repo:$GITHUB_SHA" "$repo@$ARM_DIGEST" "$repo@$AMD_DIGEST"
    index=$(public_digest "$GITHUB_SHA")
    [[ $index =~ ^sha256:[0-9a-f]{64}$ ]]
    skopeo inspect --no-creds --raw "docker://docker.io/$repo@$index" | \
      jq -e --arg arm "$ARM_DIGEST" --arg amd "$AMD_DIGEST" '
        .mediaType == "application/vnd.oci.image.index.v1+json" and
        (.manifests | length == 2 and
          all(.mediaType == "application/vnd.oci.image.manifest.v1+json" and .platform.os == "linux") and
          any(.platform.architecture == "arm64" and .digest == $arm) and
          any(.platform.architecture == "amd64" and .digest == $amd))'

    [[ $(gh api "repos/$repo/commits/main" --jq .sha) == "$GITHUB_SHA" ]] || exit 0
    # Keep the previous x86 one-liner working. Move latest once, by index digest.
    docker buildx imagetools create --prefer-index=false -t "$repo:latest-amd64" "$repo@$AMD_DIGEST"
    [[ $(public_digest latest-amd64) == "$AMD_DIGEST" ]]
    docker buildx imagetools create -t "$repo:latest" "$repo@$index"
    [[ $(public_digest latest) == "$index" ]]
    echo "Public multi-platform player: \`$repo@$index\`" >> "$GITHUB_STEP_SUMMARY"
    HUB_TOKEN="$HUB_TOKEN" python3 .github/ci/hub.py readme
    ;;
  *) exit 2 ;;
esac
