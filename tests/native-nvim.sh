#!/bin/bash
# The parent native suite already has a single-slot server listening on loopback.
set -euo pipefail
export HOME=$(mktemp -d)
# A wrapper adds headless flags only; the CLI supplies the actual startup command.
export NVIM_BIN=$(command -v nvim)
cat >"$HOME/nvim" <<'SH'
#!/bin/bash
exec "$NVIM_BIN" --headless --clean --cmd "set columns=${L4G_COLUMNS:-142} lines=42 nohidden" \
  --cmd 'autocmd VimEnter * ++once luafile /app/tests/native-nvim.lua' "$@"
SH
chmod +x "$HOME/nvim"
export PATH="$HOME:$PATH"
for L4G_COLUMNS in 142 80; do
  export L4G_COLUMNS
  timeout 70 lean4game open testgame --workspace "$HOME/Math proofs #$L4G_COLUMNS" --editor nvim
done
