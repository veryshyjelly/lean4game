FROM rust:1.92-slim-bookworm AS adapter
WORKDIR /build
RUN rustup target add wasm32-wasip2
COPY Cargo.toml Cargo.lock ./
COPY src/ src/
RUN cargo build --locked --release --target wasm32-wasip2

FROM node:26-trixie-slim AS tools
WORKDIR /grammar
RUN apt-get update && apt-get install -y --no-install-recommends clang-19 lld-19 wasi-libc ca-certificates \
    && npm install --no-audit --no-fund tree-sitter-cli@0.25.10 web-tree-sitter@0.25.10

FROM tools AS grammar
COPY grammar/grammar.js ./
RUN node_modules/.bin/tree-sitter generate --abi 14 && \
    clang-19 --target=wasm32-wasi --sysroot=/usr -nostdlib -fPIC -shared -Os \
    -Wl,--no-entry,--export=tree_sitter_leangame -Wl,--allow-undefined -Isrc src/parser.c -o leangame.wasm
COPY languages/ languages/
COPY tests/grammar.mjs vim-keymap.json ./
RUN node grammar.mjs
COPY bin/ /repo/extensions/zed/bin/
COPY tests/launcher.sh ./
RUN sh launcher.sh

FROM scratch AS package
COPY --from=adapter /build/target/wasm32-wasip2/release/lean4game.wasm /extension.wasm
COPY --from=grammar /grammar/leangame.wasm /grammars/leangame.wasm
COPY --from=grammar /grammar/languages/ /languages/
COPY extension.toml /
