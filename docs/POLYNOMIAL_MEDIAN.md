<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Median estimation from polynomial blocks

ProvenChance computes many estimator blocks from a short, explicit vector of
64-bit source words. The executable polynomial generator and word decoder
have proved joint laws. The median theorem uses the independence actually
provided by that construction.

For an odd number of blocks `B`, an integer `m > 0`, and a per-block failure
probability at most `1/4`, the proved bound is

```text
Pr[|median − target| ≥ epsilon] ≤ 2 * (24*m/B)^m.
```

Only `2*m`-wise independence of the blocks is needed. This is a polynomial
failure rate for fixed `m`. It does not give the IID exponential median bound.

## Executable source and estimator

[PolynomialBlocks.lean](../Stochastic/Randomness/PolynomialBlocks.lean)
extracts two `GF(2^32)` coefficients from each source word using the checked
SplitMix64 word permutation. It evaluates the resulting polynomial at distinct
field points, groups the results into word pairs, and applies the proved
inverse word codec. `materialize` caches coefficients and every decoded block
word once. It does not allocate a table over the field or entropy space.

With `W` uniform source words and `width` words per estimator block, selected
`k` blocks have the exact product word law whenever `k*width ≤ W`. The theorem
also requires `2*W ≤ 2^32` and `2*B*width ≤ 2^32`, so no evaluation point wraps.
[LimitedMedian.lean](../Stochastic/Statistics/LimitedMedian.lean) derives the
median rate through even centered moments, with measurability and integrability
proved for the finite block law.

[BinaryMeanAnalysis.lean](../Stochastic/Randomness/BinaryMeanAnalysis.lean)
connects the actual cached affine hash sampler to finite-population statistics.
For a population of size `2^b`, `b ≤ 32`, and `0 < n ≤ 2^32`, its mean is
unbiased and its variance is exactly `populationVariance / n`. Distinct sample
counters are pairwise independent. These results supply the median theorem's
per-block failure bound through Chebyshev's inequality.

[PolynomialMedianMean.lean](../Stochastic/Randomness/PolynomialMedianMean.lean)
provides `meanEstimate`, `mean_ideal_error`, and `mean_source_error`. The latter
transfers the complete computation to a supplied joint source law:

```text
Pr_source[bad] ≤ min 1 (scale * 2*(24*m/B)^m + slack).
```

The `LawApproximation` premise concerns all `W` words jointly. Uniform individual
word marginals are insufficient. The population and estimation target must be
fixed independently of the source. A fixed seed has no unconditional random
sampling guarantee.

## Floating-point mean

[BinaryMean.lean](../Stochastic/Numeric/BinaryMean.lean) proves finiteness and
an a priori arithmetic error bound for every source word under a checked
`Numeric.IEEE.MeanPlan`. The plan supplies positive sample count, exact count
conversion and an overflow-safe accumulation range. Input certificates account
for conversion from the specified data.

[PolynomialMedian.lean](../Stochastic/Numeric/PolynomialMedian.lean) combines
that deterministic result with polynomial-block concentration. The decoded
IEEE median has the same statistical rate at threshold
`epsilon + plan.radius`. The returned rational is the exact decoding of the
selected finite Float value; it is used for ordering and stating the guarantee.
Callers of the raw evaluation functions must establish the numerical plan and
input contracts before using these theorems.

## Checked example and evidence

The exact fixture uses population `[0,1,-2,5]`, with mean `1` and variance
`13/2`. Four source words give four-wise estimator blocks. For `B = 257`,
`n = 150`, `m = 2` and `epsilon = 1/2`, the row bound is `13/75 < 1/4` and the
median failure bound is `4608/66049 < 1/8`. These are proved in
[PolynomialMedian.lean](../StochasticTests/PolynomialMedian.lean).

The compiled runtime check compares all 257 generated block keys, rational
means and IEEE mean bits against independent carryless-convolution and word
inversion references. The reference median is `151/150`. It also checks actual
input certification, the numerical preflight and a fixed-source failure case.
All **43/43** native runtime groups passed at this checkpoint, with source and
all executable hashes checked before and after execution.

The **12 public modules**, **181 owned logical declarations**, and their
**61,572-declaration dependency closure** passed Nano 0.4.33, Lean 4.36's paranoid
kernel, both source/export correspondence checks and five false-claim controls.
The independently rejected claims alter the median, source word, polynomial
key, exact variance and failure bound.
