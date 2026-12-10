<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Bounded binary64 Exponential and Laplace sampling

The rate-one exponential and symmetric rate-one Laplace samplers decode four
complete 64-bit words into finite binary64 values. Their `sample` APIs read
exactly 32 bytes through the shared entropy-vector codec. The executable code
uses rational CDF enclosures, outward-rounded dyadic arithmetic and canonical
IEEE field construction.

```lean
import ProvenChance

open Stochastic

def replayExponential : Float := ExponentialQuantile.totalOutput ![1, 2, 3, 4]
def replayLaplace : Float := LaplaceQuantile.totalOutput ![1, 2, 3, 4]
def liveExponential : IO Float := ExponentialQuantile.sample
def liveLaplace : IO Float := LaplaceQuantile.sample
```

The public 22-module implementation passed Nano 0.4.33, Lean 4.36
paranoid checking, both source correspondences and three actual false-claim
controls. The complete 442-module tree passed the strict development gate,
including all 45 native runtime groups. The complete current independent
certificate passed both kernels for 442 modules / 12,964 owned
logical declarations, both provenance checks and all seven baselines.
Offline replay of all three whole-project exports also passed both kernels.

The exponential target is Mathlib's actual `expMeasure 1`. The Laplace target
is the equal mixture of that measure and its pushforward by negation. The
proofs establish normalization, null singletons, actual CDF formulas, CDF
transport to the uniform law and quantile identities. The exponential proof
also derives its nonnegative support and treats the actual CDF's negative
plateau explicitly.

`BoundedIEEESampler.Config` stores the computable rational oracle and its proved
finite-work budget. `BoundedIEEESampler.Model` supplies the distributional
proofs. Both concrete samplers prove every model obligation. The runtime
configuration contains no real CDF or measure.

The CDF evaluator reduces the exponential argument by 128, uses 64 exact
Taylor terms, then performs seven outward-rounded squarings on a 512-bit
dyadic grid. Containment holds at every step. The accumulated width is at
most `10^-78` on `[0,128]`; proved tails contribute at most `2^-140`.
Laplace enclosures reuse the proved exponential CDF relation on each half-line.

The signed IEEE decoder uses a 256-bit ticket and 64 binary-search steps. It
accepts only when the entire ticket interval lies inside one proved rounding
cell. Accepted outputs agree almost surely with actual IEEE nearest-even
rounding. Null rational ties are handled in the measure proofs. The explicit
failure probability under the uniform four-word law is at most `2^-128`.

`totalOutput` completes rejected tickets with positive zero. For every output
event `S` and either target measure `μ`, the proved bounds are

```text
P(total output ∈ S) ≤ P(round-nearest-even(X) ∈ S) + 2^-128,
P(round-nearest-even(X) ∈ S) ≤ P(total output ∈ S) + 2^-128,
X ~ μ.
```

The target uses the full IEEE rounder, including overflow outputs. The error
budget accounts for omitted tails and rejected intervals. It is absolute
probability error; it does not assert an exact conditional accepted law or
relative accuracy for every atom.

If the actual input law satisfies `P_source(E) ≤ scale·P_uniform(E)+slack`
for every four-word event, `source_law_approximation` transfers the result to
the rounded target with allowance `slack+scale·2^-128`. The OS reader's
physical randomness law remains an explicit source contract.

The independent test oracle contains 40 exponential and 46 Laplace ticket
cases, with predictions agreeing at 180 and 220 decimal digits. It uses
mathematical CDF/quantile formulas and exact rational IEEE thresholds.
Accepted reference margins exceed the proved `10^-78` allowance. Native
execution passed all 86 references and ten byte-source IO cases under
matching private source hashes.

General rates, locations and scales require additional parameter and overflow
analysis. A finite-output sampler cannot promise small error against an IEEE
target whose overflow mass exceeds its allowed error. The present contracts
are for the two specified rate-one laws.
