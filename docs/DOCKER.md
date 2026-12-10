<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Clean Ubuntu Docker verification and library image

The repository includes a pinned Ubuntu 24.04 Dockerfile, size/SHA-pinned
Lean 4.36.0 archives for arm64/amd64, a complete offline gate, and a source-bound
image/evidence wrapper. Docker supplies Linux; native macOS is checked separately.

```sh
python3 scripts/docker.py --platform linux/arm64
python3 scripts/docker.py --platform linux/amd64 --cpus 2 --memory 6g
```

Omit `--platform` to use the engine architecture. `--context NAME` selects an
existing Docker context. The default verification limit is 4 CPUs/12 GiB.
Allocate adequate disk for toolchain, caches, exports and image layers and
adequate VM memory on macOS. The Docker wrapper rejects OOM-killed/failing
verification containers. It removes only the container it creates and keeps
the image; it does not change the active Docker context.

The build copies public distribution sources, excluding host `.lake`, private
reviews, agent state, compiled artifacts and generated evidence. Every
fingerprinted source is hash-checked. Ubuntu/Lean archive identities and checker
binaries are checked. An unprivileged user builds in `/opt/provenchance`.
Network is used to install Ubuntu tools, pinned repositories, Mathlib cache and
hash-pinned schema-validation packages. Full verification and benchmarks run
with `--network none`. Cache/compiler/runtime supply remains documented trust;
ordinary Ubuntu packages are not byte-for-byte pinned image reproducibility.

```sh
python3 scripts/docker.py --build-arg http_proxy --build-arg https_proxy
```

Proxy variables are forwarded by name without recording their values. The
proxy must be reachable from the engine. Logs go to `.lake/docker-arm64.log` or
`.lake/docker-amd64.log`. Native macOS and Linux artifacts are never mixed.

## Use the verified image

After a successful gate, read its actual image tag from the record:
If the build used `--context NAME`, use `docker --context NAME` for these
commands too; the wrapper leaves the active Docker context unchanged.

```sh
provenchance_image=$(python3 -c 'import json; print(json.load(open("docs/CONTAINER_VALIDATION.json"))["image"])')
docker run --rm --network none "$provenchance_image" \
  median examples/observations.txt --json
```

For external input mount a readable file/directory:
Bind mounts refer to paths available on the Docker engine host. With a remote
engine, copy input using `docker cp` or arrange an engine-accessible path.

```sh
docker run --rm --network none \
  --mount type=bind,source=/absolute/path/to/data,target=/data,readonly \
  "$provenchance_image" matrix-check /data/product.txt --dimension 64 --json
```

Override the entrypoint to use the built library:

```sh
docker run --rm --network none --entrypoint lake "$provenchance_image" \
  env lean -DautoImplicit=false -DwarningAsError=true StochasticTests/ReviewRepairs.lean
```

Client files can import `ProvenChance`. A client's new proofs need their own
certification; the image's record covers its shipped snapshot.

## Evidence

`CONTAINER_VALIDATION.json` binds image ID, source fingerprint, architecture,
disabled verification network and platform-record hashes. The selected
`docs/platforms/ubuntu-24.04-ARCH/` contains certification, validation, execution
witnesses, benchmarks and the Ubuntu identity record. Main `docs/*.json` records
identify the separate native macOS run. Generated records are release artifacts,
not committed timestamp files.
