# Build from the repository root. The target runtime is never executed by the builder.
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

FROM node:26.15.1-trixie-slim AS tested
COPY --from=build /package /package
COPY --from=build /usr/local/bin/node /package/lib/lean4game/node
COPY companion/package/test.sh /test.sh
RUN --network=none sh /test.sh && touch /passed

FROM node:26.15.1-trixie-slim AS runtime
ARG SYSTEM=darwin
ARG ARCH=arm64
WORKDIR /runtime
COPY companion/package/checksums .
RUN set -eu; base=node-v26.15.1-$SYSTEM-$ARCH; file=$base.tar.gz; \
    awk -v f="$file" '$2==f' checksums >selected; test -s selected; \
    node -e 'fetch("https://nodejs.org/dist/v26.15.1/"+process.argv[1]).then(async r=>{if(!r.ok)throw Error(r.status);require("fs").writeFileSync(process.argv[1],Buffer.from(await r.arrayBuffer()))})' "$file"; \
    sha256sum -c selected && tar xzf "$file" "$base/bin/node" "$base/LICENSE" && \
    cp "$base/bin/node" node && cp "$base/LICENSE" NODE-LICENSE

FROM build AS archive
ARG SYSTEM=darwin
ARG ARCH=arm64
COPY --from=tested /passed /passed
COPY --from=runtime /runtime/node /runtime/NODE-LICENSE /package/lib/lean4game/
RUN mkdir /out && tar -C /package -czf /out/lean4game-$SYSTEM-$ARCH.tar.gz bin lib install.sh

FROM scratch
COPY --from=archive /out/ /
