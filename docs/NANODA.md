<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Packaged independent kernel

ProvenChance keeps Lean at **4.36.0** and uses unmodified upstream **nanoda
0.4.33**, commit `7aa17cf6d5aca6a298db935f5a317076db2d1e25`, as its independent
kernel. The pinned source archive and Cargo lock are shipped with the library.
The [platform manifest](../scripts/nanoda-source.json) binds each binary to
its actual build receipt and redistribution notices.

Upstream improvements to natural-number reduction and proof irrelevance
allow the same complete export to pass under 0.4.33. The upgrade changes the
checker implementation; it does not relax the axiom, source, export, frozen
statement, negative-control or replay policies. The official Lean archive
and original checker hashes remain pinned and are checked separately.

Verify the packaged source, resources, current platform binary, receipt and
reported version before use:

```sh
python3 scripts/nanoda.py
```

The checker fails if a required artifact differs from its hash, if a resource
path has a symlink component, if build provenance differs, or if the platform
has no pinned artifact. There is no fallback to another checker or version.
The verification and execution-witness records identify the selected binary
and source pins; the release gate checks that they agree with the package.

To make a candidate with Rust and Cargo **1.95.0**:

```sh
python3 scripts/nanoda.py --build-candidate .lake/checker-builds/candidate/nanoda_bin
```

This safely extracts the pinned archive and runs `cargo build --release
--locked`. It writes a binary and `.build.json` receipt, refuses to overwrite
a candidate, and does not change pins or create certification evidence. A
native macOS arm64 rebuild from the archive produced the same binary hash
as the packaged artifact.

The supplied container recipe builds Linux artifacts with a digest-pinned
Rust image. It compiles for the target architecture, using a cross linker
when the builder and target differ:

```sh
docker build --file Dockerfile.checker --platform linux/amd64 --target artifacts \
  --output type=local,dest=.lake/checker-builds/linux-amd64 .
docker build --file Dockerfile.checker --platform linux/arm64 --target artifacts \
  --output type=local,dest=.lake/checker-builds/linux-arm64 .
```

Packaged targets currently include macOS arm64, Linux aarch64 and Linux
x86_64. Both Linux binaries passed the default 128-block SR kernel export
in offline Ubuntu 24.04 containers limited to 2 CPUs and 6 GiB. The aarch64
run was native to its ARM virtual machine; the x86_64 run used emulation.
These are checker tests, not completed hosted CI or certification of the
entire current library. The main verification image runs the packaged
checker without installing Rust or building a checker during verification.

Upstream and dependency licenses are preserved in
[THIRD_PARTY_LICENSES.txt](../tools/nanoda/THIRD_PARTY_LICENSES.txt), and the
linked Rust standard-library notices in
[RUST_NOTICES.txt](../tools/nanoda/RUST_NOTICES.txt). Neither the Rust compiler
nor Cargo is redistributed. The checker implementations remain part of the
documented trust boundary.
