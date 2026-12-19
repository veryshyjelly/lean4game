# Build from the repository root. Use the workspace lock for bundling only; ship no runtime.
FROM node:26.15.1-trixie-slim AS build
WORKDIR /src
COPY package*.json ./
COPY companion/package.json companion/
COPY shared/package.json shared/
COPY client/package.json client/
COPY server/package.json server/
RUN npm ci --ignore-scripts --no-audit --no-fund
COPY shared/ shared/
COPY companion/src/ companion/src/
RUN node_modules/.bin/esbuild companion/src/cli.ts --platform=node --bundle --format=cjs \
    --outfile=/package/lib/lean4game/cli.cjs --metafile=/tmp/meta.json && \
    node -e 'const fs=require("fs");for(const dir of new Set(Object.keys(require("/tmp/meta.json").inputs).map(f=>f.match(/^.*node_modules\/(?:@[^/]+\/)?[^/]+/)?.[0]).filter(Boolean))){const license=fs.readdirSync(dir).find(f=>/^licen[cs]e(\.|$)/i.test(f));if(license)console.log(dir+"\n"+fs.readFileSync(dir+"/"+license,"utf8"))}' >/package/lib/lean4game/NOTICE
COPY LICENSE /package/lib/lean4game/
COPY companion/bin/lean4game companion/bin/lean4game-lsp /package/bin/
COPY companion/bin/run-companion /package/lib/lean4game/
COPY companion/package/install.sh /package/

FROM oven/bun:1.4.2 AS tested
COPY --from=build /package /package
COPY companion/package/test.sh /test.sh
RUN --network=none timeout 30 sh /test.sh && touch /passed

FROM build AS archive
COPY --from=tested /passed /passed
RUN mkdir /out && tar -C /package -czf /out/lean4game.tar.gz bin lib install.sh

FROM scratch
COPY --from=archive /out/ /
