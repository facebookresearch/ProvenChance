# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
FROM ubuntu:24.04@sha256:562111b88caa79c71391c0c4d3c2114a7d5c35915c20561fd893cb1e07929e6b AS system

ARG TARGETARCH
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install --yes --no-install-recommends \
    ca-certificates curl git python3 python3-pip zstd build-essential \
    && rm -rf /var/lib/apt/lists/*
ENV PATH="/opt/lean/bin:${PATH}" \
    LEAN_NUM_THREADS=1 \
    MATHLIB_CACHE_GET_URL=""
RUN useradd --create-home --uid 10001 provenchance \
    && mkdir -p /opt/provenchance /evidence \
    && chown provenchance:provenchance /opt/provenchance /evidence
WORKDIR /opt/provenchance
USER provenchance

FROM system AS toolchain
ARG TARGETARCH
USER root
COPY containers/install_toolchain.py containers/toolchains.json /tmp/provenchance-toolchain/
RUN python3 /tmp/provenchance-toolchain/install_toolchain.py "${TARGETARCH}" /opt/lean \
    && rm -rf /tmp/provenchance-toolchain
USER provenchance

FROM toolchain AS verification
COPY --chown=provenchance:provenchance lakefile.toml lake-manifest.json lean-toolchain /opt/provenchance/
RUN lake env python3 -c pass
ARG SOURCE_FINGERPRINT=""
LABEL org.provenchance.source-fingerprint="${SOURCE_FINGERPRINT}"
COPY --chown=provenchance:provenchance . /opt/provenchance/
RUN python3 scripts/cache.py \
    && rm -rf /home/provenchance/.cache/mathlib
RUN python3 scripts/schema.py
RUN python3 scripts/native_references.py --prepare
RUN lake build
ENTRYPOINT ["python3", "containers/run.py"]
CMD ["verify"]
