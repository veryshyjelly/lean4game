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
