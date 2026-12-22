<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Verification and trust

From the repository root, run `python3 scripts/check.py --quick` for development
or `python3 scripts/check.py` for full release evidence. Python **3.10+** and the
pinned Lean **4.36.0** toolchain are required. Schema checks install hash-pinned
Python packages locally under `.lake/python-validation`. The full gate writes
source-bound records only after its checks pass.

## Independent logical checking

Every discovered project Lean module must be covered, including import-only
roots, private declarations, `StochasticTools`, `Main` and `RuntimeTests`.
The exporter inventories safe logical declarations and separately identifies
recognized Lean-generated compiler helpers with safe logical parents.
Nonlogical helpers are not called kernel-certified. Every exported project
logical declaration and its required dependency closure is checked by
**nanoda 0.4.33** and **leanchecker-paranoid**. No Comparator certification is
claimed. The checker versions, toolchain archive sizes/hashes, and native binary
sizes/hashes are pinned and checked before and after certification.
Nanoda is built from the unmodified upstream source archive and Cargo lock
recorded in [nanoda-source.json](../scripts/nanoda-source.json); its source,
platform binaries, build receipts and redistribution notices are packaged
with the library. Lean remains at **4.36.0**. The official Lean distribution's
original checker pins are verified separately; they are not overwritten.

The only admitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.
Unexpected axioms, unfinished/native-decision proofs and project `unsafe`,
`partial`, `extern` or `implemented_by` declarations fail. The source scanner
handles nested comments, string and char literals, and allows imported safety
constructor names only as metadata. Exclusions apply at the repository root,
so a nested directory with an excluded-looking name cannot hide Lean sources.
Lake uses warnings as errors and disables auto-implicit variables.

The fresh in-Lean audit checks the imported `Stochastic`/`StochasticTests`
namespace declarations and required result names. It does not itself cover
all tooling/entrypoint namespaces; the complete independent export inventory
does. Required names alone do not protect statements.
