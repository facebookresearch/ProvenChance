<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Third-party notices

`StochasticTools/Export.lean` uses the Lean 4.36
[`LeanExport` APIs](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanExport/Basic.lean).
Lean is copyright Lean FRO, LLC and contributors, licensed under
[Apache-2.0](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/LICENSE).
The exporter API credits Henrik Böving; its implementation is not vendored.

Lean, mathlib, and their dependency packages retain their respective upstream
licenses. Their sources are obtained through the pinned toolchain and Lake
dependency manifest.

`Stochastic/Measurability/Automation.lean` adapts code from mathlib's
`fun_prop` tactic (`Mathlib/Tactic/FunProp/Core.lean` and `Elab.lean`,
copyright 2024 Tomáš Skřivan). That adapted code remains under Apache-2.0,
not the project's CC BY-NC 4.0 license; the upstream notice and a description
of the changes are in the file header.

Independent checking uses unmodified **nanoda 0.4.33**, from upstream commit
[`7aa17cf6…`](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25).
The source archive, locked dependency versions, platform binaries and actual
build receipts are redistributed in `tools/nanoda/`. Hashes and build inputs
are pinned in [scripts/nanoda-source.json](scripts/nanoda-source.json).
Nanoda's upstream Apache-2.0/MIT licenses and the dependency copyright and
license notices are preserved in
[THIRD_PARTY_LICENSES.txt](tools/nanoda/THIRD_PARTY_LICENSES.txt); notices for
the linked Rust standard library are in [RUST_NOTICES.txt](tools/nanoda/RUST_NOTICES.txt).
The Rust compiler, Cargo, Lean compiler and leanchecker-paranoid are obtained
from their pinned distributions and are not redistributed here. A copy of
Apache-2.0 is also included at [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt).

SplitMix64 constants and sequencing are checked against Sebastiano Vigna's
[public-domain C reference](https://prng.di.unimi.it/splitmix64.c) (2015).
The C source is not vendored. Research references and formalization scope are
listed in [docs/RESEARCH_REFERENCES.md](docs/RESEARCH_REFERENCES.md).

## Imported libraries and development tools

[FloatLib](https://github.com/lean-dojo/FloatLib/tree/7835e85cafd3cc9af7ebfe194fa36c51f5e7a97c)
is **MIT-licensed**. Its license is preserved at
[LICENSES/MIT-FloatLib.txt](LICENSES/MIT-FloatLib.txt). ProvenChance imports its
checked IEEE model and a priori numerical theorems, not `NativeFPUUnchecked`.

[PolyFun](https://github.com/Verified-zkEVM/PolyFun/tree/763245b3e84f3d96ba7e21da209ed96aea555b2d)
is Apache-2.0. ProvenChance uses its expectation program-logic interpretation
together with Lean's `Std.WP`. The pinned versions are in `lake-manifest.json`.

[doc-gen4](https://github.com/leanprover/doc-gen4/tree/b3ed25bf7905565f793c47f2a13737d742d96f14)
is a documentation-only dependency; its dependency pins are preserved in
`scripts/docgen-lock.json`. Schema validation uses hash-pinned `jsonschema`
and its dependencies in `scripts/schema-requirements.txt`, installed under
`.lake/python-validation`. Their upstream distribution license files remain
in that local installation. These development tools and binaries are not
vendored in the source release.
