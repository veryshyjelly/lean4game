#!/bin/bash

set -euo pipefail

# Limit CPU time per process to 1h
ulimit -t 3600
# NB: The RSS limit (ulimit -m) is not supported by modern linux!
# Usage: bubblewrap.sh GAME_DIR [BWRAP_OPTIONS...] -- COMMAND...
GAME_DIR="$(realpath "$1")"
shift # remove $1 from the arguments
# Older read-only deployments used the importer flag for offline toolchain selection.
if [[ ${LEAN4GAME_OFFLINE_TOOLCHAIN:-${LEAN4GAME_DISABLE_IMPORTS:-}} == true ]]; then
  # The Elan proxy writes settings even for --print-prefix. In the immutable
  # image, only allow an exact bundled release; never resolve or install one.
  toolchain="$(cat "$GAME_DIR/lean-toolchain")"
  if [[ ! $toolchain =~ ^leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
    echo 'Expected a pinned Lean release for offline play' >&2
    exit 1
  fi
  if [[ -x /opt/lean/bin/lean && -f /judge/lean-toolchain && $(cat /judge/lean-toolchain) == "$toolchain" ]]; then
    LEAN_ROOT=/opt/lean
  else
    LEAN_ROOT="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---${toolchain##*:}"
  fi
  if [[ ! -x $LEAN_ROOT/bin/lean || ! -x $LEAN_ROOT/bin/lake ]]; then
    echo "Missing offline toolchain: $toolchain" >&2
    exit 1
  fi
else
  LEAN_ROOT="$(cd "$GAME_DIR" && lean --print-prefix)"
fi

BWRAP_OPTS=()
while [ "$#" -gt 0 ] && [ "$1" != "--" ]; do
  BWRAP_OPTS+=("$1")
  shift
done
shift # remove the `--`

# Bind only the reviewed packages for this bundled game. Never interpret
# a manifest from the game or the writable imports volume as mount options.
LIBRARY_OPTS=()
if [[ $GAME_DIR =~ ^/app/server/bundled-games/([a-z0-9-]+)$ ]]; then
  bindings="/app/server/bindings/${BASH_REMATCH[1]}"
  # Only the base packages mounted here are root-owned. Do not extend Git's
  # trust to game sources, user installations or the rest of the filesystem.
  LIBRARY_OPTS+=(--ro-bind /app/server/lean /lean
    --setenv GIT_CONFIG_COUNT 1 --setenv GIT_CONFIG_KEY_0 safe.directory
    --setenv GIT_CONFIG_VALUE_0 '/game/.lake/packages/*')
  [[ -s $bindings ]] || exit 1
  while IFS= read -r pkg; do
    [[ $pkg =~ ^[A-Za-z0-9_-]+$ ]] || exit 1
    src="/judge/.lake/packages/$pkg"
    dst="$GAME_DIR/.lake/packages/$pkg"
    [[ -d $src && -d $dst && $(realpath "$src") == "$src" && $(realpath "$dst") == "$dst" ]] || exit 1
    LIBRARY_OPTS+=(--ro-bind "$src" "/game/.lake/packages/$pkg")
  done < "$bindings"
fi

GAMESERVER_PATH="/game"

# Docker forbids mounting a fresh procfs; BWRAP_BIND_PROC=true reuses the host's (read-only).
# The host's /proc doesn't match a new pid namespace (lean can't find its own executable),
# so we can't unshare the pid namespace in that case.
if [ "${BWRAP_BIND_PROC:-}" = "true" ]; then
  PROC_OPTS=(--ro-bind /proc /proc)
else
  PROC_OPTS=(--unshare-pid --proc /proc)
fi

exec bwrap \
  --ro-bind "$GAME_DIR" /game \
  --ro-bind "$LEAN_ROOT" /toolchain \
  --ro-bind /usr /usr \
  --ro-bind /etc/localtime /etc/localtime \
  --dev /dev \
  --tmpfs /tmp \
  "${PROC_OPTS[@]}" \
  --symlink usr/lib /lib \
  --symlink usr/lib64 /lib64 \
  --symlink usr/bin /bin \
  --symlink usr/sbin /sbin \
  --clearenv \
  "${LIBRARY_OPTS[@]}" \
  --setenv PATH "/bin:/usr/bin:/toolchain/bin" \
  --setenv HOME /tmp \
  --unshare-user \
  --unshare-net \
  --unshare-uts \
  --unshare-cgroup \
  --die-with-parent \
  --chdir "$GAMESERVER_PATH" \
  "${BWRAP_OPTS[@]}" \
  "$@"
