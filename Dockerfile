# Local builds bootstrap with Elan. CI supplies the digest-pinned ARM64 dependency image.
ARG LEAN_BASE=no-seed
FROM scratch AS no-seed
FROM ${LEAN_BASE} AS seed

FROM node:26-trixie-slim AS base
WORKDIR /app
RUN apt-get update && apt-get install -y --no-install-recommends \
    bubblewrap ca-certificates curl git unzip zstd \
    && rm -rf /var/lib/apt/lists/* \
    && install -d -o node -g node /app /app/server /app/server/data /app/server/games /app/server/bundled-games
ENV PATH="/home/node/.elan/bin:${PATH}"
USER node
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh \
    && sh /tmp/elan-init.sh -y --default-toolchain none --no-modify-path \
    && rm /tmp/elan-init.sh

FROM base AS build
COPY --chown=node:node package.json package-lock.json ./
COPY --chown=node:node client/package.json client/
COPY --chown=node:node server/package.json server/
RUN CYPRESS_INSTALL_BINARY=0 npm ci
COPY --chown=node:node server/lean/lean-toolchain server/lean/
RUN --mount=type=bind,from=seed,target=/seed \
    if [ -x /seed/opt/lean/bin/lean ]; then \
      test "$(cat server/lean/lean-toolchain)" = "$(cat /seed/judge/lean-toolchain)" && \
      mkdir -p /home/node/.elan/toolchains && \
      cp -a --no-preserve=ownership /seed/opt/lean "/home/node/.elan/toolchains/leanprover--lean4---$(cut -d: -f2 server/lean/lean-toolchain)"; \
    else elan toolchain install "$(cat server/lean/lean-toolchain)"; fi
COPY --chown=node:node server/lean/ server/lean/
COPY --chown=node:node client/ client/
COPY --chown=node:node server/src/ server/src/
COPY --chown=node:node server/tsconfig.json server/
RUN npm run build:client && npm run build:server

FROM build AS pilot
WORKDIR /app/server/bundled-games/local-content/compfiles-olympiad
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/Game/ Game/
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/.i18n/ .i18n/
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/Game.lean server/bundled-games/local-content/compfiles-olympiad/lakefile.lean server/bundled-games/local-content/compfiles-olympiad/lake-manifest.json server/bundled-games/local-content/compfiles-olympiad/lean-toolchain ./
RUN --mount=type=bind,from=seed,target=/seed \
    set -eu; \
    sed -n 's/^import \(Mathlib\.[^ ]*\)$/\1/p' Game/Levels/*/*.lean | LC_ALL=C sort -u > /tmp/modules; \
    if [ -d /seed/judge/.lake/packages ]; then \
      mkdir -p .lake; cp -a --no-preserve=ownership /seed/judge/.lake/packages .lake/; \
      LC_ALL=C comm -23 /tmp/modules /seed/judge/modules > /tmp/missing; \
      if [ -s /tmp/missing ]; then echo 'Update lean-base modules:'; cat /tmp/missing; exit 1; fi; \
    else lake exe cache get $(cat /tmp/modules); fi; \
    lake build

FROM base AS compfiles-extraction
COPY --from=build --chown=node:node /home/node/.elan/toolchains/ /home/node/.elan/toolchains/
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

FROM build AS checks
WORKDIR /app
USER root
RUN apt-get update && apt-get install -y --no-install-recommends \
    libasound2t64 libgbm1 libgtk-3-0t64 libnotify4 libnss3 libxss1 libxtst6 xvfb xauth \
    && rm -rf /var/lib/apt/lists/*
USER node
RUN npx cypress install
COPY --chown=node:node cypress.config.js oxfmt.config.ts oxlint.config.ts ./
COPY --chown=node:node cypress/ cypress/
RUN npm run test:build-game
CMD ["npm", "test"]

FROM pilot AS compfiles-smoke
WORKDIR /app
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/tests/smoke.ts server/bundled-games/local-content/compfiles-olympiad/tests/proof-fixtures.mjs server/bundled-games/local-content/compfiles-olympiad/tests/
CMD ["sh", "-c", "NO_BWRAP=true node --import tsx server/bundled-games/local-content/compfiles-olympiad/tests/smoke.ts"]

FROM build AS production-dependencies
RUN npm ci --omit=dev --workspace server

FROM base AS runtime
ENV NODE_ENV=production BWRAP_BIND_PROC=true PORT=8000
COPY --from=pilot /home/node/.elan/toolchains/ /home/node/.elan/toolchains/
COPY --from=production-dependencies /app/node_modules/ node_modules/
COPY --from=build /app/client/dist/ client/dist/
COPY --from=build /app/server/package.json server/package.json
COPY --from=build /app/server/dist/ server/dist/
# The pilot's Lake build compiles the shared path dependency outside the game.
COPY --from=pilot /app/server/lean/ server/lean/
RUN test -s /app/server/lean/.lake/build/lib/lean/GameServer.olean
COPY server/scripts/bubblewrap.sh server/scripts/
COPY deploy/docker/config.json server/config.json
COPY --from=pilot --chown=node:node /app/server/bundled-games/local-content/compfiles-olympiad/ /app/server/bundled-games/local-content/compfiles-olympiad/
COPY --chown=node:node server/bundled-games/local-content/compfiles-olympiad/tests/runtime.mjs server/bundled-games/local-content/compfiles-olympiad/tests/proof-fixtures.mjs server/bundled-games/local-content/compfiles-olympiad/tests/
COPY server/bundled-games/local-content/compfiles-olympiad/CREDITS.md server/bundled-games/local-content/compfiles-olympiad/LICENSE server/bundled-games/local-content/compfiles-olympiad/LICENSE-GameSkeleton server/bundled-games/local-content/compfiles-olympiad/
EXPOSE 8000
CMD ["node", "server/dist/index.js"]

FROM runtime AS compfiles-runtime-checks
CMD ["node", "server/bundled-games/local-content/compfiles-olympiad/tests/runtime.mjs"]

FROM runtime AS app
ARG TARGETARCH
RUN --mount=type=bind,source=server/bundled-games/catalog,target=/catalog \
    bash /catalog/install.sh "$TARGETARCH"
