#!/bin/bash
# The parent native suite already has a single-slot server listening on loopback.
set -euo pipefail
export HOME=$(mktemp -d)
# A wrapper adds headless flags only; the CLI supplies the actual startup command.
export NVIM_BIN=$(command -v nvim)
cat >"$HOME/nvim" <<'SH'
#!/bin/bash
# Also exercise the launcher with a plugin already installed in Neovim.
if [[ $L4G_COLUMNS == 80 ]]; then
  flags=(--cmd 'set runtimepath^=/app/lean4game.nvim' --cmd 'lua require("lean4game").setup({unicode=false})')
else
  flags=(--cmd 'inoremap <Space> existing-space')
fi
exec "$NVIM_BIN" --headless --clean "${flags[@]}" --cmd "set columns=$L4G_COLUMNS lines=42 nohidden" \
  --cmd 'autocmd VimEnter * ++once luafile /app/tests/native-nvim.lua' "$@"
SH
chmod +x "$HOME/nvim"
export PATH="$HOME:$PATH"
for L4G_COLUMNS in 142 80; do
  export L4G_COLUMNS
  timeout 70 lean4game open testgame --workspace "$HOME/Math proofs #$L4G_COLUMNS" --editor nvim
done

# Normal plugin loading: no --editor launcher, no LEAN4GAME_* path variables.
# Exercise both the game picker from an existing session and direct file opens.
export L4G_LIBRARY="$HOME/Plugin proofs #1"
lean4game config --workspace "$L4G_LIBRARY"
run_plugin() {
  timeout 60 "$NVIM_BIN" --headless --clean --cmd 'set columns=142 lines=42 nohidden' \
    --cmd 'set runtimepath^=/app/lean4game.nvim' \
    --cmd 'autocmd VimEnter * ++once luafile /app/tests/native-nvim-plugin.lua' "$@"
}
run_plugin
run_plugin --cmd 'lua require("lean4game").setup({auto_dock=false,layout="bottom",keymaps=false})' \
  -- "$L4G_LIBRARY/testgame/HelloWorld/01_proof_api_fixture.leangame"

# Play entirely in Neovim, without starting the CLI terminal.
export L4G_LIBRARY="$HOME/Native views #2"
lean4game config --workspace "$L4G_LIBRARY"
timeout 75 "$NVIM_BIN" --headless --clean --cmd 'set columns=142 lines=42 nohidden' \
  --cmd 'set runtimepath^=/app/lean4game.nvim' \
  --cmd 'lua require("lean4game").setup({ auto_dock = false })' \
  --cmd 'autocmd VimEnter * ++once luafile /app/tests/native-nvim-proof.lua'

# Each completion engine runs in a fresh Neovim process. No plugins are
# fetched at runtime; the optional nvim-checks image includes the real sources.
plugins=/app/nvim-plugins
completion() {
  lean4game config --workspace "$HOME/Completion $1"
  L4G_COMPLETION=$1 timeout 35 "$NVIM_BIN" --headless --clean --cmd 'set columns=142 lines=42' \
    --cmd "set runtimepath^=/app/lean4game.nvim${2:+,$2}" \
    --cmd 'autocmd VimEnter * ++once luafile /app/tests/native-nvim-completion.lua'
}
completion native
if [[ -d $plugins ]]; then
  completion blink "$plugins/blink"
  completion cmp "$plugins/cmp,$plugins/cmp-lsp,$plugins/cmp-lsp/after"
fi

picker() {
  lean4game config --workspace "$HOME/Picker #$1"
  L4G_PICKER=$1 timeout 60 "$NVIM_BIN" --headless --clean --cmd 'set columns=142 lines=42 nohidden' \
    --cmd "set runtimepath^=/app/lean4game.nvim${2:+,$2}" \
    --cmd 'autocmd VimEnter * ++once luafile /app/tests/native-nvim-picker.lua'
}
picker native
if [[ -d $plugins ]]; then
  picker telescope "$plugins/telescope,$plugins/plenary"
  picker snacks "$plugins/snacks"
fi
