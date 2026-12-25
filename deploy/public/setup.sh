#!/bin/sh
# Printed by the player image, executed by the player's shell. Keep the entry
# point last so a truncated download cannot start the installation.
set -eu

die() { echo "Lean4Game: $*" >&2; exit 1; }

# A child process cannot change its parent's PATH. Make the next terminal and
# Zed's login shell work without sourcing or evaluating the user's profile.
add_path() {
  case ":$PATH:" in *":$HOME/.local/bin:"*) return ;; esac
  case ${SHELL:-} in
    */zsh|zsh) profile=${ZDOTDIR:-$HOME}/.zshrc ;;
    */bash|bash) profile=$HOME/.bashrc
      if [ "$(uname -s)" = Darwin ]; then
        profile=$HOME/.bash_profile
        for file in .bash_profile .bash_login .profile; do
          if [ -f "$HOME/$file" ]; then profile=$HOME/$file; break; fi
        done
      fi ;;
    *) return ;;
  esac
  line='export PATH="$HOME/.local/bin:$PATH"'
  if ! grep -Fqx "$line" "$profile" 2>/dev/null; then
    printf '\n# Lean4Game\n%s\n' "$line" >> "$profile" && echo "Added ~/.local/bin to $profile"
  fi
}

setup() {
  zed=yes
  path=yes
  for option do
    case $option in
      --no-zed) zed=no ;;
      --no-path) path=no ;;
      *) die 'Usage: sh -s -- [--no-zed] [--no-path]' ;;
    esac
  done
  case "$(uname -s):$(uname -m)" in
    Darwin:arm64) platform=darwin-arm64 ;;
    Linux:aarch64|Linux:arm64) platform=linux-arm64 ;;
    Linux:x86_64|Linux:amd64) platform=linux-amd64 ;;
    *) die 'Use a native Apple Silicon terminal or ARM64 or x86-64 Linux with glibc.' ;;
  esac
  if [ "$(uname -s)" = Linux ]; then
    getconf GNU_LIBC_VERSION >/dev/null 2>&1 || die 'Linux requires glibc.'
  fi
  command -v docker >/dev/null || die 'Install Docker and start it first.'
  case $(docker context inspect --format '{{.Endpoints.docker.Host}}') in
    unix://*) ;;
    *) die 'Select a local Docker context first.' ;;
  esac
  # Docker selected the server platform on pull. Only use the revision that
  # printed this script, even if a previous install left another tag locally.
  revision=@REVISION@
  tags="latest $revision"
  if [ "$platform" = linux-amd64 ]; then tags="$tags latest-amd64 $revision-amd64"; fi
  image=
  for tag in $tags; do
    found=$(docker image inspect --format '{{.Id}} {{index .Config.Labels "org.opencontainers.image.revision"}}' \
      "veryshyjelly/lean4game:$tag" 2>/dev/null) || continue
    if [ "${found#* }" = "$revision" ]; then image=${found%% *}; break; fi
  done
  [ -n "$image" ] || die 'Matching image not found. Rerun the Docker install command with --pull=always.'
  work=$(mktemp -d)
  created=
  trap 'if [ -n "$created" ]; then docker rm -f "$created" >/dev/null || :; fi; rm -rf "$work"' EXIT
  trap 'exit 1' HUP INT TERM

  # Extract native code only from a fresh, isolated copy of the pulled image,
  # never from a pre-existing container selected by name.
  docker run --rm --network none --read-only "$image" tar -C /opt/lean4game -cf - \
    install-zed.sh "lean4game-$platform.tar.gz" zed > "$work/kit.tar"
  tar -xf "$work/kit.tar" -C "$work"
  tar -xzf "$work/lean4game-$platform.tar.gz" -C "$work"
  "$work/lean4game" --version >/dev/null

  if id=$(docker container inspect --format '{{.Id}}' lean4game 2>/dev/null); then
    owner=$(docker inspect --format '{{index .Config.Labels "lean4game.setup"}}:{{.Image}}' "$id")
    [ "$owner" = "1:$image" ] || die 'Container lean4game already exists with another image or configuration. See Manage a local server in doc/server/setup.md.'
  else
    id=$(docker create --name lean4game --label lean4game.setup=1 --init --read-only --tmpfs /tmp \
      -p 127.0.0.1:8000:8000 --cap-drop=ALL --security-opt no-new-privileges=true \
      --security-opt seccomp=unconfined "$image")
    created=$id
  fi
  if [ "$(docker inspect --format '{{.State.Running}}' "$id")" != true ]; then
    docker start "$id" >/dev/null || die 'Could not start lean4game. Check that port 8000 is free.'
  fi
  docker exec "$id" /app/server/scripts/bubblewrap.sh /app/server/lean -- lean --version ||
    die 'Docker could not start the Lean sandbox. See the README troubleshooting section.'

  server=http://127.0.0.1:8000
  tries=0
  until "$work/lean4game" ls --server "$server" > "$work/games" 2> "$work/error"; do
    tries=$((tries + 1))
    if [ "$tries" -ge 15 ]; then cat "$work/error" >&2; die "Could not reach $server."; fi
    sleep 1
  done
  grep -qx nng4 "$work/games" || die 'Missing the Natural Number Game in the local catalog.'
  PREFIX="$HOME/.local" sh "$work/install.sh"
  cli=$HOME/.local/bin/lean4game
  if [ "$zed" = yes ]; then sh "$work/install-zed.sh" --if-missing; fi
  created=
  if [ "$path" = yes ]; then add_path || echo 'Could not update PATH.' >&2; fi
  echo "Lean4Game is ready at $server."
  if [ "$zed" = yes ]; then echo "Restart Zed if you use it."; fi
  if [ "$(command -v lean4game || :)" = "$cli" ]; then cli=lean4game; else
    echo 'For this terminal: export PATH="$HOME/.local/bin:$PATH"'
    cli='"$HOME/.local/bin/lean4game"'
  fi
  echo "Play now: $cli open nng4 --server $server"
}

setup "$@" </dev/null
