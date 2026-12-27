ARG LEAN_BASE=docker.io/veryshyjelly/lean-base:latest
ARG TARGETARCH
ARG BASE_PLATFORM=linux/arm64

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

# The standalone test fixture does not need the catalog.
FROM base AS toolchain
COPY --chown=node:node lean/lean-toolchain lean/
RUN elan toolchain install "$(cat lean/lean-toolchain)"

# Native builds are independent of the Lean toolchain and installed catalog.
FROM rust:1.92-slim-bookworm AS workspace
WORKDIR /src
COPY Cargo.toml Cargo.lock ./
COPY catalog/aliases.json catalog/
COPY cli/Cargo.toml cli/
COPY server/Cargo.toml server/
COPY shared/Cargo.toml shared/
COPY server/src/*.rs server/src/
COPY shared/src/*.rs shared/src/

FROM workspace AS server-release
# Cargo resolves all workspace manifests, but this target needs no CLI code.
RUN --mount=type=cache,target=/usr/local/cargo/registry,sharing=locked \
    --mount=type=cache,target=/src/target,sharing=locked \
    mkdir -p cli/src /out && touch cli/src/main.rs && \
    cargo build --release --locked -p lean4game-server && cp target/release/lean4game-server /out/

FROM workspace AS sources
COPY catalog/paths.json catalog/
COPY cli/src/*.rs cli/src/
COPY cli/nvim/ cli/nvim/
COPY cli/unicode/ cli/unicode/

FROM sources AS quick-checks
RUN --mount=type=cache,target=/usr/local/cargo/registry \
    --mount=type=cache,target=/src/target \
    cargo test --workspace --locked && \
    cargo build --locked -p lean4game && cargo build --locked -p lean4game-server && \
    mkdir /out && cp target/debug/lean4game target/debug/lean4game-server /out/

CMD ["/out/lean4game", "--version"]

FROM sources AS release
ARG LEAN4GAME_RELEASE
RUN --mount=type=cache,target=/usr/local/cargo/registry \
    --mount=type=cache,target=/src/target \
    cargo build --locked --release -p lean4game && \
    mkdir /out && cp target/release/lean4game /out/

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
COPY cli/nvim/ nvim/
COPY cli/unicode/LICENSE UNICODE-LICENSE
RUN --network=none sh install.sh && ~/.local/bin/lean4game config && \
    ~/.local/bin/lean4game-lsp --help | grep -q "lsp \[ROOT\]" && \
    test -f ~/.local/share/lean4game/nvim/plugin/lean4game.lua && \
    tar czf /tmp/lean4game.tar.gz LICENSE UNICODE-LICENSE install.sh lean4game nvim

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
COPY cli/nvim/ /package/nvim/
COPY cli/unicode/LICENSE /package/UNICODE-LICENSE
ARG LEAN4GAME_RELEASE
RUN --mount=type=secret,id=iconv,required=true,target=/tmp/sdk/libiconv.tbd \
    --mount=type=cache,target=/usr/local/cargo/registry \
    --mount=type=cache,id=darwin-target,target=/src/target \
    cargo build --release --locked -p lean4game --target aarch64-apple-darwin && \
    install -m755 target/aarch64-apple-darwin/release/lean4game /package/ && \
    tar -C /package -czf /tmp/lean4game-darwin-arm64.tar.gz LICENSE UNICODE-LICENSE install.sh lean4game nvim

FROM scratch AS archive-darwin
COPY --from=package-darwin /tmp/lean4game-darwin-arm64.tar.gz /

# Build the fixture once. Runtime checks must work with the network off.
FROM toolchain AS fixture
COPY --chown=node:node lean/ lean/
COPY --chown=node:node tests/fixtures/ tests/fixtures/
RUN cd tests/fixtures/testgame && lake update -R -Kleangame.testgame --keep-toolchain && lake build
RUN mkdir -p lean/.lake && ln -s /app/tests/fixtures/testgame/.lake/packages lean/.lake/packages

# Pin the real editor used by the headless split tests. This stage is not
# included in either the server or the packaged CLI.
FROM base AS test-neovim
ARG TARGETARCH
RUN case "$TARGETARCH" in \
      arm64) arch=arm64; sha=2b7008f7f7dbf794b5d9e9a21422d629b4e46df98954b67eca1e0700c21f98b8 ;; \
      amd64) arch=x86_64; sha=c5729f72f4e1928b5a986237f6b9e0751471724734389c3d6110dab857a805a0 ;; \
      *) exit 1 ;; \
    esac && \
    curl -fsSL --retry 3 "https://github.com/neovim/neovim/releases/download/v0.13.0/nvim-linux-$arch.tar.gz" -o /tmp/nvim.tar.gz && \
    echo "$sha  /tmp/nvim.tar.gz" | sha256sum -c - && \
    mkdir nvim && tar -xzf /tmp/nvim.tar.gz -C nvim --strip-components=1 && rm /tmp/nvim.tar.gz

FROM fixture AS checks
COPY --from=test-neovim /app/nvim /opt/nvim
ENV PATH="/opt/nvim/bin:${PATH}"
COPY --from=quick-checks /out/ /usr/local/bin/
COPY tests/native* tests/
COPY cli/nvim/ /app/lean4game.nvim/
CMD ["bash", "-ec", "(cd lean && lake test); exec bash tests/native.sh"]

# Opt-in third-party integration tests; ordinary checks exercise clean Neovim.
FROM base AS nvim-plugins
COPY tests/native-nvim-deps.sh /tmp/
RUN sh /tmp/native-nvim-deps.sh

FROM checks AS nvim-checks
COPY --from=nvim-plugins /app/nvim-plugins /app/nvim-plugins

# Lean Base is published for ARM64. Reuse its layers on ARM and only the
# reviewed, portable inputs on x86. No ARM program runs on an x86 builder.
FROM --platform=${BASE_PLATFORM} ${LEAN_BASE} AS libraries-arm64
FROM scratch AS library-sources
COPY --from=libraries-arm64 /judge/lean-toolchain /judge/lakefile.toml /judge/lake-manifest.json /judge/
COPY --from=libraries-arm64 /judge/.lake/packages/verbose/LICENSE /judge/.lake/packages/verbose/PORTING.md \
    /judge/.lake/packages/verbose/Verbose.lean /judge/.lake/packages/verbose/lean-toolchain \
    /judge/.lake/packages/verbose/lakefile.toml /judge/.lake/packages/verbose/lake-manifest.json \
    /judge/.lake/packages/verbose/
COPY --from=libraries-arm64 /judge/.lake/packages/verbose/Verbose/ /judge/.lake/packages/verbose/Verbose/

FROM debian:trixie-slim AS libraries-amd64
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git unzip zstd \
    && rm -rf /var/lib/apt/lists/*
RUN curl -fsSL --retry 3 https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst -o /tmp/lean.tar.zst \
    && echo '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  /tmp/lean.tar.zst' | sha256sum -c - \
    && mkdir /opt/lean && tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean --strip-components=1 \
    && rm /tmp/lean.tar.zst
ENV PATH="/opt/lean/bin:${PATH}"
WORKDIR /judge
COPY --from=library-sources /judge/ ./
RUN --mount=type=cache,target=/root/.cache/mathlib \
    test "$(cat lean-toolchain)" = leanprover/lean4:v4.36.0 && \
    lake exe cache get && lake build Mathlib Cslib I18n && \
    test -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean && chmod -R a+rX .lake/packages
RUN --network=none lake build Verbose.English.All && chmod -R a+rX .lake/packages/verbose

FROM libraries-${TARGETARCH} AS engine
USER root
RUN apt-get update && apt-get install -y --no-install-recommends bubblewrap libatomic1 \
    && rm -rf /var/lib/apt/lists/*
# NNG imports the full module, not just the subset Mathlib compiled.
RUN --network=none cd /judge && lake build ImportGraph
WORKDIR /app
RUN useradd -m -u 1000 player && install -d -o player -g player /app/server /app/games
USER player
# Lake checks the Git pins of the read-only base packages as the build user.
RUN git config --global --add safe.directory '/judge/.lake/packages/*'
ARG LEAN_NUM_THREADS=2
COPY --chown=player:player lean/ server/lean/
RUN --network=none cd server/lean && test "$(cat lean-toolchain)" = "$(cat /judge/lean-toolchain)" && \
    mkdir .lake && ln -s /judge/.lake/packages .lake/packages && lake build

# Validate every lock before any game builds. Only the allowlists flow into
# the game stages, so a source edit doesn't invalidate the other games.
FROM engine AS plan
RUN --network=none --mount=type=bind,source=games,target=/app/server/bundled-games \
    --mount=type=bind,from=node-base,source=/usr/local/bin/node,target=/usr/local/bin/node \
    --mount=type=bind,source=catalog,target=/catalog node /catalog/build.mjs

FROM engine AS game
COPY catalog/compile.sh /compile.sh

# BEGIN generated catalog (catalog/sync.sh)
FROM game AS game-analysis
COPY --from=plan /app/server/bindings/analysis server/bindings/analysis
COPY --chown=player:player games/analysis/ server/bundled-games/analysis/
RUN --network=none --mount=type=cache,target=/slot-a,sharing=locked sh /compile.sh

FROM game AS game-geometry
COPY --from=plan /app/server/bindings/geometry server/bindings/geometry
COPY --chown=player:player games/geometry/ server/bundled-games/geometry/
RUN --network=none --mount=type=cache,target=/slot-a,sharing=locked sh /compile.sh

FROM game AS game-knights
COPY --from=plan /app/server/bindings/knights server/bindings/knights
COPY --chown=player:player games/knights/ server/bundled-games/knights/
RUN --network=none --mount=type=cache,target=/slot-b,sharing=locked sh /compile.sh

FROM game AS game-linalg
COPY --from=plan /app/server/bindings/linalg server/bindings/linalg
COPY --chown=player:player games/linalg/ server/bundled-games/linalg/
RUN --network=none --mount=type=cache,target=/slot-a,sharing=locked sh /compile.sh

FROM game AS game-logic
COPY --from=plan /app/server/bindings/logic server/bindings/logic
COPY --chown=player:player games/logic/ server/bundled-games/logic/
RUN --network=none --mount=type=cache,target=/slot-b,sharing=locked sh /compile.sh

FROM game AS game-nng4
COPY --from=plan /app/server/bindings/nng4 server/bindings/nng4
COPY --chown=player:player games/nng4/ server/bundled-games/nng4/
RUN --network=none --mount=type=cache,target=/slot-a,sharing=locked sh /compile.sh

FROM game AS game-number-theory
COPY --from=plan /app/server/bindings/number-theory server/bindings/number-theory
COPY --chown=player:player games/number-theory/ server/bundled-games/number-theory/
RUN --network=none --mount=type=cache,target=/slot-b,sharing=locked sh /compile.sh

FROM game AS game-proofs
COPY --from=plan /app/server/bindings/proofs server/bindings/proofs
COPY --chown=player:player games/proofs/ server/bundled-games/proofs/
RUN --network=none --mount=type=cache,target=/slot-a,sharing=locked sh /compile.sh

FROM game AS game-proofs-verbose
COPY --from=plan /app/server/bindings/proofs-verbose server/bindings/proofs-verbose
COPY --chown=player:player games/proofs-verbose/ server/bundled-games/proofs-verbose/
RUN --network=none --mount=type=cache,target=/slot-b,sharing=locked sh /compile.sh

FROM game AS game-quantum
COPY --from=plan /app/server/bindings/quantum server/bindings/quantum
COPY --chown=player:player games/quantum/ server/bundled-games/quantum/
RUN --network=none --mount=type=cache,target=/slot-a,sharing=locked sh /compile.sh

FROM game AS game-robo
COPY --from=plan /app/server/bindings/robo server/bindings/robo
COPY --chown=player:player games/robo/ server/bundled-games/robo/
RUN --network=none --mount=type=cache,target=/slot-b,sharing=locked sh /compile.sh

FROM game AS game-stg4
COPY --from=plan /app/server/bindings/stg4 server/bindings/stg4
COPY --chown=player:player games/stg4/ server/bundled-games/stg4/
RUN --network=none --mount=type=cache,target=/slot-b,sharing=locked sh /compile.sh

FROM game AS game-vector
COPY --from=plan /app/server/bindings/vector server/bindings/vector
COPY --chown=player:player games/vector/ server/bundled-games/vector/
RUN --network=none --mount=type=cache,target=/slot-a,sharing=locked sh /compile.sh

FROM game AS game-verify
COPY --from=plan /app/server/bindings/verify server/bindings/verify
COPY --chown=player:player games/verify/ server/bundled-games/verify/
RUN --network=none --mount=type=cache,target=/slot-b,sharing=locked sh /compile.sh

FROM engine AS runtime
COPY --from=plan /app/server/bindings/ server/bindings/
COPY --from=plan /app/server/community.json server/bundled-games/
COPY --link --from=game-analysis /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-geometry /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-knights /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-linalg /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-logic /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-nng4 /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-number-theory /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-proofs /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-proofs-verbose /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-quantum /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-robo /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-stg4 /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-vector /app/server/bundled-games/ /app/server/bundled-games/
COPY --link --from=game-verify /app/server/bundled-games/ /app/server/bundled-games/
# END generated catalog
RUN --network=none for binding in server/bindings/*; do \
    test -s "server/bundled-games/${binding##*/}/.lake/gamedata/game.json" || exit 1; done

FROM runtime AS app
ENV LEAN4GAME_OFFLINE_TOOLCHAIN=true BWRAP_BIND_PROC=true PORT=8000
COPY --from=server-release /out/lean4game-server /usr/local/bin/
COPY server/scripts/bubblewrap.sh server/scripts/
COPY deploy/docker/config.json server/config.json
EXPOSE 8000
CMD ["lean4game-server"]
