<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Finite binary64 Gaussian sampling

`GaussianQuantile.totalOutput` decodes four complete 64-bit words into a finite
binary64 value. `GaussianQuantile.sample` runs the same decoder after reading
32 bytes through `EntropyVector.fromSource`. The implementation uses exact
rational CDF enclosures and constructs the output from proved canonical IEEE
fields. Its execution does not call a floating-point transcendental function.

```lean
import ProvenChance

open Stochastic

def replayGaussian : Float :=
  GaussianQuantile.totalOutput ![1, 2, 3, 4]

def liveGaussian : IO Float := GaussianQuantile.sample
```

The input words form a little-endian 256-bit ticket. Every word contributes
all 64 of its bits. The sampler searches the signed finite binary64 grid,
including separate negative and positive zero encodings, using 64 search
steps. Adaptive rational Taylor enclosures use at most 512 terms and have
proved central width at most `10^-78`. Proved Mills bounds cover the tails.

The internal decoder `nativeOutput` returns an `Option Float`. It accepts only
when the entire ticket cell lies inside proved CDF bounds for one IEEE rounding
cell. Accepted outputs agree almost surely with FloatLib's actual nearest-even
rounding of a standard Gaussian. Rational midpoint ties form a Gaussian-null
set. The proof establishes measurability of the complete FloatLib real rounder,
including its adaptive queries and overflow behavior.

Under the uniform law on the complete four-word input, the internal failure
probability is at most `2^-128`. `totalOutput` completes a rejected ticket with
positive zero and returns a finite value for every input. This completion has
proved error in both directions for every set of binary64 outputs:

```text
P(total output ∈ S) ≤ P(round-nearest-even(Z) ∈ S) + 2^-128,
P(round-nearest-even(Z) ∈ S) ≤ P(total output ∈ S) + 2^-128,
Z ~ Normal(0, 1).
```

The target is FloatLib's full IEEE rounded Gaussian law, including overflow
outputs. The proof charges the omitted tail and rejected-cell mass to the
error bound. It does not normalize the accepted submeasure or assert that
conditioning on successful decoding preserves the target law. The bound is
absolute probability error, not relative error for every atom.

`distanceCertificate` connects this result to the library's source-law
calculus. If the actual four-word source satisfies
`P_source(E) ≤ scale · P_uniform(E) + slack` for every input event, then its
decoded law satisfies the same comparison with the rounded Gaussian target,
with additive allowance `slack + scale · 2^-128`. An OS byte reader supplies
the input bytes; its physical randomness law remains a source contract.

The principal theorems are `totalOutput_finite`, `native_failure_two_pow128`,
`total_event_upper`, `total_event_lower`, `total_law_approximation`,
`rounded_law_approximation`, and `source_law_approximation` in
`Stochastic.Sampling.Gaussian.Total`, `.NativeLaw`, and `.Distance`.
The generic partial-law, completion, countable-oracle measurability and signed
IEEE grid tools are reusable independently of the Gaussian sampler.

The earlier `GaussianBlocks` and `GaussianSampler` rational-table APIs remain
available for their separate coupling and numerical-error contracts. Their
coarse table counts are runtime facts; they do not establish this new rounded
Gaussian law. Parameterized Gaussian, Exponential and Laplace transformations
need their own output-range and law proofs.

The complete private implementation passed Nano 0.4.33, Lean 4.36's paranoid
kernel, both source-correspondence checks and four actual false-claim controls:
547 owned logical declarations and a 53,746-declaration dependency closure.
