ARG LEAN_BASE=docker.io/veryshyjelly/lean-base:latest
ARG TARGETARCH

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

# The standalone test fixture and AMD64 fallback don't need the ARM64 catalog.
FROM base AS toolchain
COPY --chown=node:node lean/lean-toolchain lean/
RUN elan toolchain install "$(cat lean/lean-toolchain)"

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

FROM sources AS quick-checks
RUN --mount=type=cache,target=/usr/local/cargo/registry \
    --mount=type=cache,target=/src/target \
    cargo test --workspace --locked && \
    cargo build --locked -p lean4game && cargo build --locked -p lean4game-server && \
    mkdir /out && cp target/debug/lean4game target/debug/lean4game-server /out/

CMD ["/out/lean4game", "--version"]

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

# Optional cross build. Zig supplies the system library definitions except iconv.
FROM sources AS package-darwin
RUN apt-get update && apt-get install -y --no-install-recommends python3-pip && \
    pip install --break-system-packages --no-cache-dir ziglang==0.14.1 && \
    rustup target add aarch64-apple-darwin
COPY cli/package/darwin-cc /usr/local/bin/
ENV CC_aarch64_apple_darwin=/usr/local/bin/darwin-cc \
    CARGO_TARGET_AARCH64_APPLE_DARWIN_LINKER=/usr/local/bin/darwin-cc \
    MACOSX_DEPLOYMENT_TARGET=13.0
COPY LICENSE cli/package/install.sh /package/
COPY cli/unicode/LICENSE /package/UNICODE-LICENSE
RUN --mount=type=secret,id=iconv,required=true,target=/tmp/sdk/libiconv.tbd \
    --mount=type=cache,target=/usr/local/cargo/registry \
    --mount=type=cache,id=darwin-target,target=/src/target \
    cargo build --release --locked -p lean4game --target aarch64-apple-darwin && \
    install -m755 target/aarch64-apple-darwin/release/lean4game /package/ && \
    tar -C /package -czf /tmp/lean4game-darwin-arm64.tar.gz LICENSE UNICODE-LICENSE install.sh lean4game

FROM scratch AS archive-darwin
COPY --from=package-darwin /tmp/lean4game-darwin-arm64.tar.gz /

# Build the fixture once. Runtime checks must work with the network off.
FROM toolchain AS fixture
COPY --chown=node:node lean/ lean/
COPY --chown=node:node tests/fixtures/ tests/fixtures/
RUN cd tests/fixtures/testgame && lake update -R -Kleangame.testgame --keep-toolchain && lake build
RUN mkdir -p lean/.lake && ln -s /app/tests/fixtures/testgame/.lake/packages lean/.lake/packages

FROM fixture AS checks
COPY --from=quick-checks /out/ /usr/local/bin/
COPY tests/native* tests/
CMD ["bash", "-ec", "(cd lean && lake test); exec bash tests/native.sh"]

# Only ARM64 ships the community games. Reuse the base's package layers in place.
FROM ${LEAN_BASE} AS runtime-arm64
USER root
RUN apt-get update && apt-get install -y --no-install-recommends bubblewrap libatomic1 \
    && rm -rf /var/lib/apt/lists/*
# NNG imports the full module, not just the subset Mathlib compiled.
RUN --network=none cd /judge && lake build ImportGraph
WORKDIR /app
RUN useradd -m -u 1000 player && install -d -o player -g player /app/server /app/games
USER player
# Lake checks the Git pins of root-owned base packages as the build user.
ARG GIT_CONFIG_COUNT=1
ARG GIT_CONFIG_KEY_0=safe.directory
ARG GIT_CONFIG_VALUE_0=/judge/.lake/packages/*
ARG LEAN_NUM_THREADS=3
COPY --chown=player:player lean/ server/lean/
RUN --network=none cd server/lean && test "$(cat lean-toolchain)" = "$(cat /judge/lean-toolchain)" && \
    mkdir .lake && ln -s /judge/.lake/packages .lake/packages && lake build
COPY --chown=player:player games/ server/bundled-games/
COPY catalog/community.json server/bundled-games/
RUN --network=none --mount=type=bind,from=node-base,source=/usr/local/bin/node,target=/usr/local/bin/node \
    --mount=type=bind,source=catalog/build.mjs,target=/build.mjs node /build.mjs

FROM debian:trixie-slim AS runtime-amd64
WORKDIR /app
RUN apt-get update && apt-get install -y --no-install-recommends bubblewrap git libatomic1 libstdc++6 \
    && rm -rf /var/lib/apt/lists/* \
    && useradd -m -u 1000 player && install -d -o player -g player /app/server /app/games
USER player
COPY --from=toolchain --chown=player:player /home/node/.elan/toolchains/ /home/player/.elan/toolchains/

FROM runtime-${TARGETARCH} AS app
ENV LEAN4GAME_OFFLINE_TOOLCHAIN=true BWRAP_BIND_PROC=true PORT=8000
COPY --from=release /out/lean4game-server /usr/local/bin/
COPY server/scripts/bubblewrap.sh server/scripts/
COPY deploy/docker/config.json server/config.json
EXPOSE 8000
CMD ["lean4game-server"]
