# Local builds bootstrap with Elan. CI supplies the digest-pinned ARM64 dependency image.
ARG LEAN_BASE=no-seed
ARG APP_RUNTIME=runtime
FROM scratch AS no-seed
FROM ${LEAN_BASE} AS seed

FROM node:26-trixie-slim AS node-base
WORKDIR /app
RUN chown node:node /app

FROM node-base AS base
RUN apt-get update && apt-get install -y --no-install-recommends \
    bubblewrap ca-certificates curl git unzip zstd \
    && rm -rf /var/lib/apt/lists/* \
    && install -d -o node -g node /app/server /app/games /app/server/bundled-games
ENV PATH="/home/node/.elan/bin:${PATH}"
USER node
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh \
    && sh /tmp/elan-init.sh -y --default-toolchain none --no-modify-path \
    && rm /tmp/elan-init.sh

# Keep the toolchain and compiled game on the runtime's own layer chain.
# Neither the Node build tree nor a second copy of Mathlib belongs in it.
FROM base AS toolchain
COPY --chown=node:node lean/lean-toolchain lean/
RUN --mount=type=bind,from=seed,target=/seed \
    if [ -x /seed/opt/lean/bin/lean ]; then \
      test "$(cat lean/lean-toolchain)" = "$(cat /seed/judge/lean-toolchain)" && \
      mkdir -p /home/node/.elan/toolchains && \
      cp -a --no-preserve=ownership /seed/opt/lean "/home/node/.elan/toolchains/leanprover--lean4---$(cut -d: -f2 lean/lean-toolchain)"; \
    else elan toolchain install "$(cat lean/lean-toolchain)"; fi

FROM node-base AS manifests
USER node
COPY --chown=node:node package.json package-lock.json ./
COPY --chown=node:node cli/package.json cli/
COPY --chown=node:node server/package.json server/
COPY --chown=node:node shared/package.json shared/

FROM manifests AS dependencies
RUN npm ci --ignore-scripts
COPY --chown=node:node shared/ shared/

FROM dependencies AS build
COPY --chown=node:node server/src/ server/src/
COPY --chown=node:node server/tsconfig.json server/
RUN node_modules/.bin/tsc -p server

FROM build AS quick-checks
COPY --chown=node:node server/tests/ server/tests/
CMD ["npm", "run", "test:server"]

FROM dependencies AS cli-checks
COPY --chown=node:node cli/src/ cli/src/
COPY --chown=node:node cli/tsconfig.json cli/
COPY --chown=node:node cli/tests/ cli/tests/
CMD ["sh", "-c", "node_modules/.bin/tsc -p cli && npm run test:cli"]

FROM manifests AS reference-cli
RUN npm ci --omit=dev --workspace @lean4game/cli --ignore-scripts
COPY --chown=node:node shared/ shared/
COPY --chown=node:node cli/src/ cli/src/
RUN mkdir -p /home/node/.lean4game /app/proofs
WORKDIR /app/proofs
ENTRYPOINT ["node", "/app/cli/src/cli.ts"]

# A self-contained Lean game exercises the real API without a catalog or GUI.
FROM toolchain AS checks
COPY --chown=node:node package.json ./
COPY --chown=node:node lean/ lean/
COPY --chown=node:node tests/fixtures/ tests/fixtures/
RUN npm run test:build-game
COPY --from=build /app/node_modules/ node_modules/
COPY --from=build /app/shared/ shared/
COPY --from=build /app/server/package.json server/package.json
COPY --from=build /app/server/dist/ server/dist/
COPY --chown=node:node server/tests/ server/tests/
COPY --chown=node:node cli/src/ cli/src/
COPY --from=build /app/cli/ cli/
COPY --chown=node:node cli/tsconfig.json cli/
COPY --chown=node:node server/src/ server/src/
COPY --chown=node:node server/tsconfig.json server/
COPY --chown=node:node oxfmt.config.ts oxlint.config.ts ./
CMD ["npm", "test"]

# Native builds are independent of the Lean toolchain and installed catalog.
FROM rust:1.92-slim-bookworm AS sources
WORKDIR /src
COPY Cargo.toml Cargo.lock ./
COPY catalog/aliases.json catalog/
COPY cli/Cargo.toml cli/
COPY server/Cargo.toml server/
COPY shared/Cargo.toml shared/
COPY cli/src/*.rs cli/src/
COPY cli/unicode/ cli/unicode/
COPY server/src/*.rs server/src/
COPY shared/src/*.rs shared/src/

FROM sources AS native
RUN --mount=type=cache,target=/usr/local/cargo/registry \
    --mount=type=cache,target=/src/target \
    cargo test --workspace --locked && cargo build --workspace --locked && \
    mkdir /out && cp target/debug/lean4game target/debug/lean4game-server /out/

FROM sources AS release
RUN --mount=type=cache,target=/usr/local/cargo/registry \
    --mount=type=cache,target=/src/target \
    cargo build --workspace --locked --release && \
    mkdir /out && cp target/release/lean4game target/release/lean4game-server /out/

FROM debian:trixie-slim AS cli
COPY --from=release /out/lean4game /usr/local/bin/
RUN useradd -m -u 1000 player && install -d -o player -g player /home/player/.lean4game /home/player/Lean4GameProofs
USER player
WORKDIR /home/player/Lean4GameProofs
ENTRYPOINT ["lean4game"]

FROM cli AS package-linux
WORKDIR /tmp/package
COPY --from=release /out/lean4game ./
COPY LICENSE cli/package/install.sh ./
COPY cli/unicode/LICENSE UNICODE-LICENSE
RUN --network=none sh install.sh && ~/.local/bin/lean4game config && \
    ~/.local/bin/lean4game-lsp --help | grep -q "lsp \[ROOT\]" && \
    tar czf /tmp/lean4game.tar.gz LICENSE UNICODE-LICENSE install.sh lean4game

FROM scratch AS archive
COPY --from=package-linux /tmp/lean4game.tar.gz /

FROM checks AS native-checks
COPY --from=native /out/ /usr/local/bin/
COPY tests/native* tests/
CMD ["bash", "tests/native.sh", "lean4game-server"]

# Node is mounted only for catalog assembly. The serving image contains no JS runtime.
FROM debian:trixie-slim AS runtime
WORKDIR /app
RUN apt-get update && apt-get install -y --no-install-recommends \
    bubblewrap ca-certificates curl git libatomic1 libstdc++6 zstd \
    && rm -rf /var/lib/apt/lists/* \
    && useradd -m -u 1000 player && install -d -o player -g player /app/server /app/games /app/server/bundled-games
USER player
COPY --from=toolchain --chown=player:player /home/node/.elan/toolchains/ /home/player/.elan/toolchains/
COPY lean/lean-toolchain lean/
RUN --mount=type=bind,from=seed,target=/seed \
    --mount=type=bind,from=node-base,source=/usr/local/bin/node,target=/usr/local/bin/node \
    --mount=type=bind,source=catalog,target=/catalog \
    if [ -x /seed/opt/lean/bin/lean ]; then node /catalog/share.mjs seed; fi
ENV LEAN4GAME_OFFLINE_TOOLCHAIN=true BWRAP_BIND_PROC=true PORT=8000
COPY --from=release /out/lean4game-server /usr/local/bin/
COPY server/scripts/bubblewrap.sh server/scripts/
COPY deploy/docker/config.json server/config.json
EXPOSE 8000
CMD ["lean4game-server"]

FROM ${APP_RUNTIME} AS app
ARG TARGETARCH
RUN --mount=type=bind,from=node-base,source=/usr/local/bin/node,target=/usr/local/bin/node \
    --mount=type=bind,source=catalog,target=/catalog \
    bash /catalog/install.sh "$TARGETARCH"
