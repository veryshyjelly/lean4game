#!/bin/sh
# Test-only plugins. Pin both the source revision and archive bytes. None
# are installed on a player's machine or in a CLI or server image.
set -eu
fetch() {
  repo=$1 dir=$2 rev=$3 sha=$4
  mkdir -p "nvim-plugins/$dir"
  curl -fsSL --retry 3 "https://codeload.github.com/$repo/tar.gz/$rev" -o /tmp/plugin.tar.gz
  echo "$sha  /tmp/plugin.tar.gz" | sha256sum -c -
  tar -xzf /tmp/plugin.tar.gz -C "nvim-plugins/$dir" --strip-components=1
  rm /tmp/plugin.tar.gz
}
fetch Saghen/blink.cmp blink 327fff91fe6af358e990be7be1ec8b78037d2138 \
  0a433354033c28378dae3e53699564b864b6f7a1392dc18ebc032d391d7c46b7
fetch hrsh7th/nvim-cmp cmp fe29aba4117227a6df637bc41e4b4fb4e98864a0 \
  4d9b389f996902976a40efc88d12621ea2e049e571010653c9c1583176b20066
fetch hrsh7th/cmp-nvim-lsp cmp-lsp cd4ee08a988deb47ac3726f418fb27fe1a95729d \
  3d9d9df73c7e68d6aa438a33722a7670e73f59490cdfef0df0f24c39691c28da
fetch nvim-lua/plenary.nvim plenary 74b06c6c75e4eeb3108ec01852001636d85a932b \
  d9e7562417b49f4c9c0bf6f7edeb1d798665d967dbfaad428b893c28f36478ba
fetch nvim-telescope/telescope.nvim telescope 1e1bab730218eaf97fce743be3f56e51075928ac \
  3740b5d6499412bc053477745d467024904b773bae6ec14e21fcc18b46f5767d
fetch folke/snacks.nvim snacks f0b53692ffae53647b2cfd2627e8d9254994fa04 \
  dadfcb5ced3d55ec3d353d97edbe1865eadf60ec2dbb6e874dd0a6329130c9d0
