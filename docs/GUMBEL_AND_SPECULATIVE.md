<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Executed Gumbel sampling and speculative correction

The Gumbel sampler compares its actual binary64 output law with the softmax of
the stored, binary64-scaled logits. The implementation validates its input,
requests one complete entropy buffer, computes both logarithms with the pinned
correctly rounded implementation, and returns the smallest index among tied
maximum scores. Its probability theorems cover arbitrary sets of output labels.

`Stochastic.GumbelMidpoint.fromArraySource` accepts an array of stored logits,
a stored temperature, and a byte reader. `fromArraySystem` uses
`IO.getRandomBytes`. The array must be nonempty, the temperature finite and
positive, and each scaled logit finite with absolute value at most 1,024.
The admitted vocabulary contains at most 150,000 entries. Validation finishes
before the entropy request. The reader receives one request for exactly eight
bytes per entry; a short response, long response or reader error remains an
error. The same validated profile supplies the executable and theorem APIs.

Each word contributes its upper 32 bits to the open midpoint grid
`(2k + 1) / 2^33`. The proof derives that grid's discrepancy, both logarithm
errors and the score-addition error. A product CDF argument bounds every label
event without a vocabulary-squared factor. For a validated profile,
`Profile.softmax_error` bounds the error of an individual softmax mass and
`Profile.total_variation` bounds probability total variation by the computed
rational `errorBudget`. `Profile.total_variation_vocabulary_limit` proves that
this budget is at most `1 / 50000` throughout the admitted vocabulary range.
Mathlib's `tvDist` is the full variation norm, so these probability TV theorems
use `tvDist / 2`.
At the 150,000-label limit the worst-case probability TV budget is about
`1.75e-5`, against softmax of the stored binary64-scaled logits; it is not the
`2^-128` bound of the continuous inverse-CDF samplers.

The ideal comparison distribution uses the exact real values represented by
the stored scaled logits. The executable performs scaling in binary64. The
native tests compare its scaling, both logs, every noisy score, tie selection
and byte replay with independently generated exact IEEE references. A proved
iterative argmax also passes the 150,000-entry runtime boundary.

`Stochastic.Speculative.hybridFromStoredSource` accepts stored target and draft
weight vectors, a fuel budget and a byte reader. `prepareHybrid` validates the
probability vectors and selects the proposal implementation. Draft weights
within the proved positive Gumbel range use the weighted Gumbel proposal.
Other valid vectors, including vectors containing zeros, subnormals or extreme
finite weights, use the exact DDG proposal. Totals are handled as exact
rationals behind the stored weights, including cases whose binary64 sum would
overflow. Nonfinite weights, negative weights and zero total mass are rejected
before entropy.

Correction uses a fresh independent word block and the existing exact
speculative plan. Its result retains acceptance, rejection, exhaustion and
actual query cost. `HybridPlan.error` computes the selected proposal and
correction error; `HybridPlan.output_tv` proves the target-law TV bound.
`HybridPlan.reference_read_approx` also includes the actual complete reader and
codec behavior. `HybridPlan.actual_read_approx` transfers this result through
a supplied law for the whole reader response, charging its joint source defect
once. The weighted implementation derives its Gumbel proposal defect from the
stored draft weights rather than requiring a caller to assert it.
The hybrid bound depends on the chosen `fuel`. Its uncapped error expression
can be at least one for small fuel and then gives no informative TV guarantee.

The library's reference law is uniform independent complete words. System
entropy and deterministic generators each need a justified relationship to
that reference law for statistical use. The source-transfer theorems express
that relationship explicitly. A fixed deterministic seed remains a
deterministic execution.

The reproducible reference scripts cover 72 Gumbel vectors, 160 weighted
speculative cases and 100 DDG fallback cases. The hybrid suite also replays all
160 weighted cases through its automatic dispatch. Fuel-zero and exhausted
results, malformed readers, invalid profiles and the large vocabulary boundary
are included. `python3 scripts/native_references.py` regenerates the exact
fixture JSON and public Lean fixture bytes with the hash-pinned reference
dependency.

See [Gumbel source APIs](../Stochastic/Sampling/Gumbel/Source.lean),
[probability TV theorems](../Stochastic/Sampling/Gumbel/TotalVariation.lean),
[hybrid preparation and execution](../Stochastic/Sampling/Speculative/Hybrid/Prepared.lean)
and [complete reader-law transfer](../Stochastic/Sampling/Speculative/Hybrid/ReadLaw.lean).
