<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Seed sources and quantitative guarantees

The older diagnostic finite-seed mean/SGD algorithm is a deterministic function of a UInt64 seed. Its
uniform-seed theorem describes an ensemble of executions. The exact deviation
in a particular CLI report needs no probability assumption.

## Source contracts

[`LawApproximation`](../Stochastic/Randomness/Approximation.lean) records

```text
P(E) ≤ γ Q(E) + δ    for every seed event E.
```

`P` is the declared actual law; `Q` is the reference law. `γ` controls likelihood
inflation and `δ` controls additive event error. Neither is inferred from the
observed seed. `LawCertificate` stores executable nonnegative rational
coefficients with a proof of this contract. Its `bound B` returns
`min(1, γB + δ)`, and `transfer` proves the corresponding probability inequality
when the reference event has probability at most the nonnegative bound `B`.

`map` handles deterministic algorithm outputs and other observables. Chaining
contracts `(γ₁, δ₁)` and `(γ₂, δ₂)` gives
`(γ₁γ₂, δ₁ + γ₁δ₂)`. `conditional_transfer` bounds seed selection by dividing
the transferred numerator by the actual acceptance mass, which must be
positive. It also caps the result at one. The acceptance denominator remains
explicit; an empty selection has no claimed conditional guarantee.

[`CLI.SourceGuarantees`](../Stochastic/CLI/SourceGuarantees.lean) transfers these
contracts to the actual fixed-horizon finite-seed mean and quadratic-SGD
functions, including returned numerical radii. It also covers bounded stopping
timeouts and conditioning on seed acceptance. The model bounds fix the dataset,
algorithm, tolerance, and horizon. A choice made after inspecting the seed needs
an appropriate bound for that joint or simultaneous event.

## Exact sparse certificates

[`SparseLaw`](../Stochastic/Randomness/SparseLaw.lean) stores a finite support,
nonnegative rational masses, zero mass outside that support, and total mass one.
`ofCounts` normalizes supplied integer weights with a proved positive total.
These tables describe a source model. An empirical histogram alone does not
prove that an unknown physical source has that model.

For a constant reference atom mass `w` and a chosen nonnegative multiplier `γ`,
the executable defect is

```text
δγ = ∑seed ∈ support max(0, P(seed) - γw).
```

`approximation` proves the all-event contract. `excess_eq` identifies the
positive-defect witness event. `approximation_iff` proves that a proposed
nonnegative rational slack is valid exactly when it is at least `δγ`;
`certificate_optimal` gives the smallest-slack property. This optimizes slack
at the chosen multiplier. It does not optimize the multiplier or claim to
compute a particular algorithm's exact error probability.

The computation traverses the declared support, even for a UInt64 reference
space with `2^64` elements. Its cost also depends on the supplied mass lookup
and rational arithmetic. The proofs do not enumerate the whole reference space.

The independently checked finite regression model has masses
`[7/10, 2/10, 1/10, 0]` against four uniform atoms:

| Multiplier `γ` | Smallest slack `δγ` |
| --- | --- |
| `0` | `1` |
| `1/2` | `13/20` |
| `1` | `9/20` |
| `2` | `1/5` |
| `4` | `0` |

The native regression independently enumerates all sixteen events and compares
their maximal defect with the computed certificate. A Lean regression proves
that slack `2/5` is invalid at multiplier one.

[`SeedLaw.sparseCertificate`](../Stochastic/Randomness/SeedLaw.lean) specializes
this to uniform UInt64 reference mass `1/2^64`. For example:

```lean
module
public import Stochastic.Randomness.SeedLaw

@[expose] public section
open Stochastic

def fixedSource : SparseLaw UInt64 := SparseLaw.pointMass 42
def fixedCertificate := SeedLaw.sparseCertificate fixedSource 1 (by norm_num)
```

The smallest slack for that deterministic source at multiplier one is
`1 - 1/2^64`, as proved in `StochasticTests.SeedLaws.point_mass_slack`.
Treating it as a uniform source with zero slack would be false.

`atomCapCertificate` covers nonsparse models when every atom has a justified
upper bound `c`. It gives multiplier `2^64 · c` and zero slack. A min-entropy
premise can supply `c = 2⁻ᵏ`; naming an entropy device or testing a few outputs
does not establish that premise.

## Entropy acquisition and replay

```sh
lake exe provenchance mean examples/observations.txt \
  --samples 2000 --seed random --epsilon 0.25 --json
```

The report includes the actual numeric seed and `seed_source: system_entropy`.
Reusing that numeric seed reproduces the computation. The default remains seed
42; explicit numeric seeds have `seed_source: explicit_fixed_seed`.

[`Entropy`](../Stochastic/Randomness/Entropy.lean) uses little-endian encoding:
byte `i` has weight `256^i`. `decode` accepts exactly eight bytes and reads each
byte with a bounds proof. `decode_encode` and `encode_decode` prove both round
trips. The ascending-byte fixture `[0,1,2,3,4,5,6,7]` yields
`506097522914230528` (`0x0706050403020100`).

`uniform_seed_law` proves that the ideal IID uniform eight-byte vector law maps
to the uniform UInt64 law. `source_approximation` transfers an explicit
quantitative contract for any whole-byte-vector source through the same codec.
Uniform individual byte marginals do not suffice for the joint-law premise.

`fromSource` accepts an injectable reader; invalid lengths and reader failures
propagate. `fromSystem` calls Lean's `IO.getRandomBytes`, whose documentation
does not promise cryptographic security. The physical entropy law is an external
contract. No custom axiom equates the OS operation with the ideal byte law.
For a reader that can fail, the delivered-byte law must account for that
selection. A uniform raw source does not automatically give uniform successful
deliveries if failures depend on the bytes. The selection theorem exposes the
acceptance denominator; no theorem here certifies a device's failure probability.
`CLI.resolveSeed` resolves a request once and retains the resulting seed;
pure `evaluateReport` rejects unresolved requests instead of silently using 42.

## Evidence and scope

All project logical declarations, including these source contracts, private
helpers, and regressions, are covered by the full nanoda and Lean replay gate.
Current source fingerprints and counts are recorded in
[`CERTIFICATION.json`](CERTIFICATION.json) and
[`VALIDATION.json`](VALIDATION.json); the Ubuntu records are separate.
The gate also exercises source/export correspondence and negative controls.
Native entropy tests establish codec behavior, errors, and replay, not the
probability law of a physical source.

The event-defect mathematics is classical hockey-stick divergence and
approximate-lifting reasoning.

## Native multiword applications

The `median` and `matrix-check` commands use `--seed-words`, not the older
single-seed protocol. `EntropyVector` proves arbitrary fixed-length word-vector
codecs, including 128/256-bit aliases. `FieldSeeds` proves exact whole-vector
rejection and the normalized successful joint field law. Native median uses a
separate word for each block; Freivalds uses a separate word per coordinate.
Uniform individual word marginals do not imply the required joint law, and
consecutive SplitMix64 outputs are not substituted for independent entropy.
