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

FROM ${APP_RUNTIME} AS app
ARG TARGETARCH
COPY server/bundled-games/catalog/runtime.mjs server/bundled-games/catalog/runtime.mjs
RUN --mount=type=bind,source=server/bundled-games/catalog,target=/catalog \
    bash /catalog/install.sh "$TARGETARCH"
