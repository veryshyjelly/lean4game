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
    && install -d -o node -g node /app/server /app/server/games /app/server/bundled-games
ENV PATH="/home/node/.elan/bin:${PATH}"
USER node
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh \
    && sh /tmp/elan-init.sh -y --default-toolchain none --no-modify-path \
    && rm /tmp/elan-init.sh

# Keep the toolchain and compiled game on the runtime's own layer chain.
# Neither the Node build tree nor a second copy of Mathlib belongs in it.
FROM base AS toolchain
COPY --chown=node:node server/lean/lean-toolchain server/lean/
RUN --mount=type=bind,from=seed,target=/seed \
    if [ -x /seed/opt/lean/bin/lean ]; then \
      test "$(cat server/lean/lean-toolchain)" = "$(cat /seed/judge/lean-toolchain)" && \
      mkdir -p /home/node/.elan/toolchains && \
      cp -a --no-preserve=ownership /seed/opt/lean "/home/node/.elan/toolchains/leanprover--lean4---$(cut -d: -f2 server/lean/lean-toolchain)"; \
    else elan toolchain install "$(cat server/lean/lean-toolchain)"; fi
COPY --chown=node:node server/lean/ server/lean/

FROM node-base AS dependencies
USER node
COPY --chown=node:node package.json package-lock.json ./
COPY --chown=node:node client/package.json client/
COPY --chown=node:node server/package.json server/
COPY --chown=node:node shared/package.json shared/
COPY --chown=node:node companion/package.json companion/
RUN CYPRESS_INSTALL_BINARY=0 npm ci

# Node executes the erasable TypeScript directly; no browser or Lean toolchain.
FROM node-base AS companion-deps
USER node
COPY --chown=node:node package.json package-lock.json ./
COPY --chown=node:node shared/package.json shared/
COPY --chown=node:node companion/package.json companion/
RUN npm ci --workspace companion --include-workspace-root=false --ignore-scripts
COPY --chown=node:node shared/ shared/
COPY --chown=node:node companion/src/ companion/src/

FROM companion-deps AS companion-checks
COPY --chown=node:node companion/tsconfig.json companion/
COPY --chown=node:node companion/tests/ companion/tests/
CMD ["sh", "-c", "node_modules/.bin/tsc -p companion && node --test companion/tests/*.test.mjs"]

FROM companion-deps AS companion
RUN mkdir -p /home/node/.lean4game /app/proofs
WORKDIR /app/proofs
ENTRYPOINT ["node", "/app/companion/src/cli.ts"]

FROM dependencies AS build
COPY --chown=node:node shared/ shared/
COPY --chown=node:node client/ client/
COPY --chown=node:node server/src/ server/src/
COPY --chown=node:node server/tsconfig.json server/
RUN npm run build:client && npm run build:server

FROM toolchain AS pilot
WORKDIR /app/server/bundled-games/local-content/compfiles-olympiad
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/Game/ Game/
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/.i18n/ .i18n/
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/Game.lean server/bundled-games/local-content/compfiles-olympiad/lakefile.lean server/bundled-games/local-content/compfiles-olympiad/lake-manifest.json server/bundled-games/local-content/compfiles-olympiad/lean-toolchain ./
RUN set -eu; \
    sed -n 's/^import \(Mathlib\.[^ ]*\)$/\1/p' Game/Levels/*/*.lean | LC_ALL=C sort -u > /tmp/modules; \
    lake exe cache get $(cat /tmp/modules); \
    lake build

FROM toolchain AS compfiles-extraction
WORKDIR /app
RUN mkdir compfiles-audit && cd compfiles-audit && git init \
    && git fetch --depth=1 https://github.com/dwrensha/compfiles.git d5377252e05b2a66b3d79974987dbe04e153f588 \
    && git checkout --detach FETCH_HEAD
RUN --mount=type=cache,id=compfiles-d5377252,target=/app/compfiles-audit/.lake,uid=1000,gid=1000,sharing=locked \
    cd compfiles-audit && rm -f .lake/packages/*/.git/index.lock \
    && lake exe cache get && lake build Compfiles && lake exe extractProblems

FROM pilot AS compfiles-audit
COPY --from=compfiles-extraction --chown=node:node /app/compfiles-audit/ /app/compfiles-audit/
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/tests/coverage*.mjs /app/server/bundled-games/local-content/compfiles-olympiad/tests/
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/coverage.json server/bundled-games/local-content/compfiles-olympiad/formulations.json /app/server/bundled-games/local-content/compfiles-olympiad/
ENTRYPOINT ["node", "/app/server/bundled-games/local-content/compfiles-olympiad/tests/coverage.mjs", "/app/compfiles-audit"]
CMD ["--report"]

# No Lean toolchain, browser download, or game catalog needed for the fast loop.
FROM build AS quick-checks
COPY --chown=node:node server/tests/ server/tests/
CMD ["sh", "-c", "npm run i18n:check && node --test server/tests/*.test.mjs"]

FROM toolchain AS checks
WORKDIR /app
USER root
RUN apt-get update && apt-get install -y --no-install-recommends \
    libasound2t64 libgbm1 libgtk-3-0t64 libnotify4 libnss3 libxss1 libxtst6 xvfb xauth \
    && rm -rf /var/lib/apt/lists/*
COPY --from=dependencies --chown=node:node /app/ /app/
USER node
RUN npx cypress install
COPY --chown=node:node cypress.config.js oxfmt.config.ts oxlint.config.ts ./
COPY --chown=node:node cypress/ cypress/
RUN npm run test:build-game
COPY --from=build /app/shared/ shared/
COPY --from=build --chown=node:node /app/client/ client/
COPY --from=build --chown=node:node /app/server/ server/
COPY --chown=node:node server/tests/testgame.mjs server/tests/
CMD ["sh", "-c", "node --test server/tests/testgame.mjs && npm test"]

FROM pilot AS compfiles-smoke
WORKDIR /app
COPY --from=build /app/shared/ shared/
COPY --from=build /app/node_modules/ node_modules/
COPY --from=build /app/package.json package.json
COPY --from=build /app/server/package.json /app/server/tsconfig.json server/
COPY --from=build /app/server/src/ server/src/
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/tests/smoke.ts server/bundled-games/local-content/compfiles-olympiad/tests/proof-fixtures.mjs server/bundled-games/local-content/compfiles-olympiad/tests/
CMD ["sh", "-c", "NO_BWRAP=true node --import tsx server/bundled-games/local-content/compfiles-olympiad/tests/smoke.ts"]

# The workspace lock marks tsx as devOptional (Vite peer). Omit both
# classes in the server-only install; the client build needs its native peers.
FROM node-base AS production-dependencies
USER node
COPY --chown=node:node package.json package-lock.json ./
COPY --chown=node:node client/package.json client/
COPY --chown=node:node server/package.json server/
COPY --chown=node:node shared/package.json shared/
COPY --chown=node:node companion/package.json companion/
RUN npm ci --omit=dev --omit=optional --workspace server
RUN test ! -e /app/node_modules/tsx
RUN node -e 'require("express"); require("vscode-jsonrpc")'

FROM toolchain AS runtime
RUN --mount=type=bind,from=seed,target=/seed \
    --mount=type=bind,source=server/bundled-games/catalog,target=/catalog \
    if [ -x /seed/opt/lean/bin/lean ]; then node /catalog/share.mjs seed; fi
WORKDIR /app
ENV NODE_ENV=production BWRAP_BIND_PROC=true PORT=8000
COPY --from=production-dependencies /app/node_modules/ node_modules/
COPY --from=build /app/shared/ shared/
COPY --from=build /app/client/dist/ client/dist/
COPY --from=build /app/server/package.json server/package.json
COPY --from=build /app/server/dist/ server/dist/
COPY server/scripts/bubblewrap.sh server/scripts/
COPY deploy/docker/config.json server/config.json
EXPOSE 8000
CMD ["node", "server/dist/index.js"]

FROM runtime AS compfiles-runtime-checks
COPY --from=pilot /app/server/lean/ server/lean/
COPY --from=pilot /app/server/bundled-games/ server/bundled-games/
RUN test -s /app/server/lean/.lake/build/lib/lean/GameServer.olean
RUN test -s /app/server/bundled-games/local-content/compfiles-olympiad/.lake/gamedata/game.json
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/tests/runtime.mjs server/bundled-games/local-content/compfiles-olympiad/tests/proof-fixtures.mjs server/bundled-games/local-content/compfiles-olympiad/tests/
COPY server/bundled-games/local-content/compfiles-olympiad/CREDITS.md server/bundled-games/local-content/compfiles-olympiad/LICENSE server/bundled-games/local-content/compfiles-olympiad/LICENSE-GameSkeleton server/bundled-games/local-content/compfiles-olympiad/
CMD ["node", "server/bundled-games/local-content/compfiles-olympiad/tests/runtime.mjs"]

FROM ${APP_RUNTIME} AS app
ARG TARGETARCH
COPY server/bundled-games/catalog/runtime.mjs server/bundled-games/catalog/runtime.mjs
RUN --mount=type=bind,source=server/bundled-games/catalog,target=/catalog \
    bash /catalog/install.sh "$TARGETARCH"
