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

## Frozen contracts and export comparison

The library contains **4,344 written theorem/lemma commands**, including
**90 explicitly private commands**. The separate export count of
**8,284 named public library environment theorems** includes generated
equations, helper proofs and constructor facts. The units must not be combined
or described as the same number of authored mathematical results.

Thirteen baselines protect **9,054 distinct frozen heads**, every named
public library theorem and all **726 public CLI definitions**.
The four report functions are explicitly protected, including reachable
statistical and numerical radius calculations and JSON construction. All twelve
predecessor files remain byte-identical. [Exact repair amendments](../scripts/contracts-release-review-amendments.json)
record the necessary mixed-language, common-reader and content-dependent
watermark model changes. They pin complete replacement graphs, original hashes,
all added/changed/removed reachable declarations and rationale. No predecessor
headline is retired. The additional baseline covers the new API. The
2026-12-09 rename from CounterLaw to ProvenChance changed only the program name
inside 13 CLI usage and version string literals of that additional baseline,
`contracts-release-review.json`; no other frozen node changed.

| Baseline | Protected headlines | Declaration closure |
| --- | ---: | ---: |
| [contracts.json](../scripts/contracts.json) | 26 | 418 |
| [contracts-v0.4.json](../scripts/contracts-v0.4.json) | 26 | 273 |
| [contracts-native-laws.json](../scripts/contracts-native-laws.json) | 18 | 289 |
| [contracts-hutchinson-grid53.json](../scripts/contracts-hutchinson-grid53.json) | 16 | 222 |
| [contracts-sketch-median.json](../scripts/contracts-sketch-median.json) | 32 | 264 |
| [contracts-gaussian-native.json](../scripts/contracts-gaussian-native.json) | 32 | 222 |
| [contracts-exponential-laplace.json](../scripts/contracts-exponential-laplace.json) | 53 | 275 |
| [contracts-continuous-compiler.json](../scripts/contracts-continuous-compiler.json) | 81 | 483 |
| [contracts-moment-invariants.json](../scripts/contracts-moment-invariants.json) | 29 | 141 |
| [contracts-categorical-block.json](../scripts/contracts-categorical-block.json) | 23 | 213 |
| [contracts-watermarks.json](../scripts/contracts-watermarks.json) | 61 | 433 |
| [contracts-library-api.json](../scripts/contracts-library-api.json) | 7843 | 11572 |
| [contracts-release-review.json](../scripts/contracts-release-review.json) | 814 | 2070 |

Closure counts overlap and are not a distinct declaration total. The
[written inventory](SOURCE_THEOREMS.json) and [strict statement packet](HEADLINE_STATEMENTS.md)
come from the current source and Lean environment. Missing-name rejection is
checked. Freezing prevents later regressions; it does
not establish that the frozen mathematics expresses the intended algorithm or
record independent human mathematical/originality approval.

The full-library gate rejects a newly named public library theorem unless
it has an explicit frozen contract. It also rejects valid source weakenings
or reachable model changes even when both kernels accept the altered terms.
The new complete baseline was tested with a genuine private source/export
that replaces the final affine maximal theorem by `True`: strict compilation,
complete provenance and both kernels accept that changed mathematics, while
the complete registry rejects its weakened statement.

The gate compares canonical expressions, universes, binder annotations and
reachable definition/opaque/datatype bodies. Theorem proof bodies may change.
Private helper types remain covered by the complete mathematical exports;
explicit private names are not promoted to public interfaces. A baseline
addition needs truthful provenance and refuses to overwrite an earlier file.
Byte-offset indexing and a bounded expression cache keep unrelated proof
nodes out of the contract-comparison working set. Complete exported proofs
still pass both pinned kernels.

The native-law baseline has one narrowly pinned compiler-metadata
compatibility rule. Only its original snapshot digest and two known
explicit-to-implicit binder annotations in the compiler-generated
`CategoricalDigits.Table.Cache.grow.match_1` helper are recognized. After those
two fields are restored in a comparison copy, every remaining canonical node
must equal the original frozen snapshot. The baseline file is unchanged.
Public headline annotations, integer values, types, model bodies and other
snapshots have no exception. Seven guard tests check these exclusions.
[BinderMetadata.lean](../Stochastic/Verification/BinderMetadata.lean) proves
the general dependent forall and lambda equalities by `rfl`; binder annotations
do not change kernel terms' meaning. The certification record reports each
recognized field explicitly. This rule does not alter source/export
correspondence or independent kernel checking.

A separate source/export comparison binds every serialized declaration to the
full imported private `.olean` environment: names, universes, types, bodies,
mutual blocks, recursors and safety are compared. Proved in-memory codecs and
expression provenance validate structural relationships. The executable IO and
NDJSON/Python parsers are not proved. This correspondence is a round trip
against compiled module data, not independent recovery of the author's intended
statement from text. Frozen contracts provide the additional source-change
check for their documented coverage. Neither mechanism proves that a statement
is the right statistical specification.

Negative controls require kernels to reject ill-typed proofs and forbidden
axioms. They also require source comparison to reject a valid proof of a
changed exported statement, and the frozen contract check to reject a weakened
source statement that both kernels accept. Logical checking, provenance and
specification protection are different forms of evidence.

## Native execution witnesses

`Verification.Machine` proves a finite chronological arithmetic compiler and
trace-checker soundness for its model. Generated witnesses reduce each recorded
Float.Model operation, generator update and index choice, then connect the
trace to the actual diagnostic mean/SGD evaluator. They are compiled, exported,
structurally compared and checked by both kernels without `native_decide`.
Altering output bits or final generator state must fail checking.

The required release profile now includes **41 executions**: all 12 legacy
finite-seed/SplitMix diagnostic fixtures, six buffered-bit fixtures, three
pairwise SR and four general k-wise SR fixtures, three native even-moment
fixtures, three fixed-vector SR fixtures, three Clopper–Pearson fixtures, three
AMS fixtures and four categorical fixtures. The full default 1,000-draw
categorical report has its own complete scoped certificate; the remaining
three categorical release fixtures and the final current-fingerprint profile
still require successful runs. Historical records apply only to their own
recorded source and executable hashes.

Each generated module is an ownership root, including all private declarations
and all three compiled parts. Both kernels check the dependency closure and
both provenance graphs bind the exported statements to the imported module
parts. Complete report fixtures additionally bind the actual input, native
executable and trace and archive the false-output/source/count/bound controls.
This checks the recorded execution and the generic source theorems; it does
not certify all native instructions, every CLI process or arbitrary hardware.
The legacy finite-witness sample ceiling remains 4,096.

```sh
python3 scripts/finite_witness.py examples/observations.txt \
  --samples 1000 --seed 42 --algorithm mean --report .lake/observed.json
```

NaN payloads are outside the finite Float-model certificate; nonfinite
executions certify the exact fallback rather than native NaN payload bits.
Generated sources, traces, exports, all three compiled parts, inventories,
provenance reports, checker receipts, diagnostics and negative controls are
collected from `.lake/certification` into complete release evidence archives.
Separate macOS and Ubuntu archives are required; their hashes are bound by the
source release manifest and `SHA256SUMS`. Actual current full platform runs are
still required before packaging can pass.

## Native and platform checks

The gate requires at least 38 native groups, including adaptive stored-Float
rounding, three-query prediction and the original 64-coordinate IID regression;
126 diagnostic CLI cases and 44 native application cases. Additional required
coverage includes 50 anytime, 47 even-moment, 34 Clopper–Pearson, 41 AMS, 43
buffered-bit, 34 pairwise SR, 36 general k-wise SR, 55 fixed-vector SR and 51
categorical cases. Independent Python Fraction/IEEE/modular models
check outputs, input conversion, error formulas, seed replay, decoder failure,
actual first/delayed/no stopping, matrix modular aliasing and 64-by-64 execution.
Every successful JSON output is checked with the published Draft 2020-12 schema.
Input regressions include multibyte UTF-8 across a 64 KiB chunk boundary and the
raw-line limit. Timings are measurements, not performance proofs.

Dependency HEADs must match all manifest revisions, with no modified or
untracked source/config files. This detects stale/edited checkouts; it does not
prove downloaded `.olean` files were built from those source revisions. The
Mathlib cache client, cache infrastructure and binary/source correspondence
remain build trust. Required imported proof closures are independently replayed;
unused dependency modules are not certified by this record.

The Docker wrapper builds without host `.lake` data, checks the source snapshot,
uses pinned Ubuntu/Lean archive identities, runs verification and benchmarks
with networking disabled, rejects OOM/failing containers and preserves hashes.
Native macOS is checked separately. Configured hosted jobs are not observed
runs.

## Fresh artifacts and remaining trust

The fingerprint covers Lean/Python sources, scripts' pinned JSON/TXT policies,
output schemas, dependency/toolchain pins, workflows, Docker code and fixtures.
Human documentation, license/notice files and generated evidence are excluded,
so a documentation typo does not invalidate term checking. Packaging hashes **all**
distributed documents and records separately; prose still needs factual review.
Git ignores generated JSON and API/platform artifacts.

`CERTIFICATION.json`, `VALIDATION.json`, `EXECUTION_WITNESSES.json` and
`BENCHMARKS.json` must match the current fingerprint. The release script also
requires matching clean Ubuntu and native macOS evidence and both frozen
contract baselines. It produces a deterministic source archive with a complete
file-hash manifest, not a remote publication.

Unverified file IO/parsers, Lean compilation/runtime, cache supply, independent
checker implementations, OS entropy law and physical hardware remain trusted.
The physical source law is never inferred from testing or added as an axiom.
Theorems are true under explicit assumptions; kernel acceptance alone does not
establish originality, real-world source calibration, or absence of all bugs.

## Offline evidence replay

Run `python3 scripts/replay_evidence.py ARCHIVE --sha256 DIGEST` to verify every
archived artifact and rerun both locally pinned independent kernels on every
complete export specification. The public replay has passed for the scoped
36-module/879-declaration bundle. Extraction rejects links, path escapes,
duplicate or unlisted files, duplicate JSON keys, changed private module parts,
corrupt gzip footers and hidden trailing archive data. All 64 current archive,
collector, platform, replay and release guard tests pass.

Replay preserves and validates archived source/export correspondence reports;
it does not recompile the source or claim a fresh source comparison. A fresh
comparison requires the exact pinned dependencies, module data and exporter.
Archives never supply an executable checker: replay verifies and uses the
installed Nano and Lean checker pins.
