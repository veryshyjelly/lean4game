#!/usr/bin/env bash
# PRs check out the synthetic merge. Compare to its target, not the last push.
set -euo pipefail
checks=false
runtime=false
if [[ $GITHUB_EVENT_NAME != pull_request || $(git rev-parse HEAD^1) != "$BASE_SHA" ]]; then
  checks=true
  runtime=true
else
  # Treat renames as deletion + addition. Neither filenames nor commit messages
  # are interpolated into shell source or GitHub outputs.
  files=$(mktemp)
  trap 'rm -f "$files"' EXIT
  git diff --name-only --no-renames -z "$BASE_SHA" HEAD >"$files"
  while IFS= read -r -d '' file; do
    case $file in
      README.md|SECURITY.md|AGENTS.md|doc/*|.github/ISSUE_TEMPLATE/*) ;;
      cli/Cargo.toml|catalog/aliases.json|catalog/paths.json) checks=true; runtime=true ;;
      cli/*|tests/*|compose.yaml|LICENSE) checks=true ;;
      games/*|catalog/*|server/scripts/*|deploy/docker/*) runtime=true ;;
      *) checks=true; runtime=true ;;
    esac
  done <"$files"
fi
printf 'checks=%s\nruntime=%s\n' "$checks" "$runtime"
