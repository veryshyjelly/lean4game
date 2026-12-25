#!/bin/sh
# Verify the downloads with no source tree, network or preinstalled player.
set -eu
root=$(mktemp -d)
export HOME="$root"
export PATH="$HOME/.local/bin:$PATH"
cd /assets
sha256sum -c SHA256SUMS
mkdir "$HOME/cli" "$HOME/extension" "$HOME/bundle"
case $(uname -m) in
  x86_64) arch=amd64 ;;
  aarch64|arm64) arch=arm64 ;;
  *) exit 1 ;;
esac
tar -xzf "lean4game-linux-$arch.tar.gz" -C "$HOME/cli"
sh "$HOME/cli/install.sh"
lean4game doctor --offline
lean4game upgrade --help | grep -Fq -- '--check'
test ! -e "$HOME/.lean4game"
test ! -e "$HOME/Lean4GameProofs"
lean4game --version
if [ -n "${EXPECTED_VERSION:-}" ]; then test "$(lean4game --version)" = "lean4game $EXPECTED_VERSION"; fi
cmp "$HOME/cli/nvim/plugin/lean4game.lua" "$HOME/.local/share/lean4game/nvim/plugin/lean4game.lua"
tar -xzf lean4game-zed.tar.gz -C "$HOME/extension"
sh "$HOME/extension/install-zed.sh"
tar -xzf lean4game-kit.tar.gz -C "$HOME/bundle"
HOME="$root/fresh" sh "$root/bundle/install.sh" --zed
cmp "$HOME/.local/bin/lean4game" "$HOME/fresh/.local/bin/lean4game"
file=.local/share/zed/extensions/installed/lean4game/extension.wasm
cmp "$HOME/$file" "$HOME/fresh/$file"

# Replay Docker's two local exports with the artifacts built by CI. Run the
# checkout installer without a Docker socket, a writable checkout or a server.
export HOME="$root/source player" arch root
mkdir -p "$HOME/bin"
export PATH="$HOME/.local/bin:$HOME/bin:/usr/bin:/bin"
cat > "$HOME/bin/docker" <<'SH'
#!/bin/sh
set -eu
case "$*" in
  "build --platform linux/$arch --target archive --output type=local,dest="*" .")
    cp "/assets/lean4game-linux-$arch.tar.gz" "${7#type=local,dest=}/lean4game.tar.gz" ;;
  "build --output type=local,dest="*" zed")
    cp -R "$root/bundle/zed" "${3#type=local,dest=}" ;;
  *) exit 2 ;;
esac
SH
chmod +x "$HOME/bin/docker"
/checkout/install.sh
cmp "$root/cli/lean4game" "$HOME/.local/bin/lean4game"
test ! -e "$HOME/$file"
/checkout/install.sh --zed
cmp "$root/bundle/zed/extension.wasm" "$HOME/$file"
"$HOME/.local/bin/lean4game" doctor --offline
