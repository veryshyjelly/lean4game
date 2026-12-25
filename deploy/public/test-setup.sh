#!/bin/sh
# Run the piped installer in an isolated home. Stub Docker, not the native CLI;
# the test container needs neither a privileged daemon socket nor Internet.
set -eu
cd /opt/lean4game
export HOME='/tmp/new player' SHELL=/bin/zsh PATH="/tmp:$PATH"
mkdir "$HOME"
: "${EXPECTED_REVISION:?expected the build commit}"
cat > /tmp/docker <<'SH'
#!/bin/sh
set -eu
echo "$*" >>/tmp/calls
case $1 in
  context) echo unix:///var/run/docker.sock ;;
  image)
    case "$5" in
      veryshyjelly/lean4game:latest)
        if [ -e /tmp/stale ]; then echo 'sha256:other stale'; else echo "sha256:test $EXPECTED_REVISION"; fi ;;
      veryshyjelly/lean4game:latest-amd64)
        test -e /tmp/legacy && echo "sha256:test $EXPECTED_REVISION" ;;
      *) exit 1 ;;
    esac ;;
  run) test "$6" = sha256:test; shift 6; exec "$@" ;;
  container) test -f /tmp/container && echo fixture ;;
  inspect) case $3 in
    *Labels*) cat /tmp/container ;;
    *Running*) if [ -e /tmp/running ]; then echo true; else echo false; fi ;;
    *) exit 2 ;;
  esac ;;
  create) echo 1:sha256:test > /tmp/container; echo fixture ;;
  start) touch /tmp/running ;;
  exec) test -e /tmp/running && test ! -e /tmp/block ;;
  rm) test "$2:$3" = '-f:fixture'; rm /tmp/container /tmp/running ;;
  *) exit 2 ;;
esac
SH
chmod +x /tmp/docker
install_player() { cat setup.sh | sh -s -- "$@"; }
# Never take native code from a previous release.
touch /tmp/stale
if install_player; then exit 1; fi
if grep -q '^run ' /tmp/calls; then exit 1; fi
rm /tmp/stale
: > /tmp/calls
# Any existing unrelated container is left untouched.
echo other >/tmp/container
if install_player; then exit 1; fi
test "$(cat /tmp/container)" = other
rm /tmp/container
touch /tmp/block
if install_player; then exit 1; fi
test ! -e /tmp/container
test ! -e "$HOME/.local/bin/lean4game"
rm /tmp/block
node -e 'require("node:http").createServer((req,res) => {
  if (req.url !== "/api/games") res.statusCode = 404
  res.end(JSON.stringify(["nng4"]))
}).listen(8000, "127.0.0.1")' &
pid=$!
trap 'kill "$pid"' EXIT
install_player --no-zed --no-path
case $(uname -m) in
  x86_64) arch=amd64 ;;
  aarch64|arm64) arch=arm64 ;;
  *) exit 1 ;;
esac
grep -q ' veryshyjelly/lean4game:latest$' /tmp/calls
if grep -q ' veryshyjelly/lean4game:latest-amd64$' /tmp/calls; then exit 1; fi
grep -Fq "lean4game-linux-$arch.tar.gz" /tmp/calls
test ! -e "$HOME/.zshrc"
test ! -e "$HOME/.local/share/zed"
grep -Fq -- '-p 127.0.0.1:8000:8000 --cap-drop=ALL --security-opt no-new-privileges=true --security-opt seccomp=unconfined' /tmp/calls
cli=$HOME/.local/bin/lean4game
"$cli" config --server https://example.org
rm /tmp/running
install_player
extension=$HOME/.local/share/zed/extensions/installed/lean4game
cmp zed/extension.wasm "$extension/extension.wasm"
echo keep > "$extension/extension.wasm"
install_player
grep -qx keep "$extension/extension.wasm"
test "$(grep -c '^export PATH=' "$HOME/.zshrc")" = 1
. "$HOME/.zshrc"
lean4game doctor --server http://127.0.0.1:8000
lean4game config | grep -F https://example.org
test "$(lean4game ls --server http://127.0.0.1:8000)" = nng4
test "$(grep -c '^create ' /tmp/calls)" = 2
if [ "$arch" = amd64 ]; then
  touch /tmp/stale /tmp/legacy
  install_player --no-zed --no-path
  grep -q ' veryshyjelly/lean4game:latest-amd64$' /tmp/calls
fi
