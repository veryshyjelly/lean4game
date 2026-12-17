FROM debian:trixie-slim@sha256:a72b4433de1cf7d6bae0c4cee74d0547f58601a643b3375f070c51600d63b6b2 AS libraries

ARG TARGETARCH
RUN apt-get update && apt-get install -y --no-install-recommends \
        ca-certificates curl git unzip zstd \
    && rm -rf /var/lib/apt/lists/*
RUN case "$TARGETARCH" in \
        amd64) asset=lean-4.36.0-linux.tar.zst; sha=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb ;; \
        arm64) asset=lean-4.36.0-linux_aarch64.tar.zst; sha=35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726 ;; \
        *) exit 1 ;; \
    esac \
    && curl --fail --silent --show-error --location --retry 3 \
        "https://github.com/leanprover/lean4/releases/download/v4.36.0/$asset" -o /tmp/lean.tar.zst \
    && printf '%s  %s\n' "$sha" /tmp/lean.tar.zst | sha256sum --check \
    && mkdir /opt/lean \
    && tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean --strip-components=1 \
    && rm /tmp/lean.tar.zst

ENV PATH="/opt/lean/bin:$PATH"
WORKDIR /judge
COPY lean-toolchain lakefile.toml lake-manifest.json modules ./
RUN --mount=type=cache,target=/root/.cache/mathlib \
    test "$(cat lean-toolchain)" = leanprover/lean4:v4.36.0 \
    && lake exe cache get $(cat modules) \
    && test -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Ring.olean \
    && chmod -R a+rX .lake/packages
