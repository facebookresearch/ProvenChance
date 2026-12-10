<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Parameterized continuous samplers

The public library provides Exponential samplers with a validated positive
rate and Gaussian/Laplace samplers with a rational location and validated
positive scale. The runtime parameters contain exact rationals and erased
positivity proofs. They contain no real-valued probability measure.

| Family | Executable namespace | Rounded reference law |
| --- | --- | --- |
| Exponential | `Stochastic.ExponentialRateQuantile` | Mathlib `expMeasure rate.value`, followed by IEEE nearest-even rounding |
| Gaussian | `Stochastic.LocationScaleQuantile`, family `.gaussian` | Mathlib `gaussianReal location (scale.value^2)`, followed by IEEE nearest-even rounding |
| Laplace | `Stochastic.LocationScaleQuantile`, family `.laplace` | The proved location/scale image of the standard Laplace measure, followed by IEEE nearest-even rounding |

`PositiveParameter.fromRational` and `PositiveParameter.fromFloat` validate
rates and scales. `LocationScaleQuantile.Parameters.fromRational` and
`.fromFloat` validate both affine parameters. Float constructors decode the
stored binary64 value exactly. They accept positive subnormal scales and
rates, including the smallest positive subnormal, and the largest finite
value. Nonpositive scales/rates, nonfinite Float parameters and NaN locations
are rejected. Rational locations have no artificial magnitude restriction.

`nativeOutput` returns `Option Float` and exposes rejected tickets.
`totalOutput` completes those tickets with positive zero. `totalProgram`
describes that same total decoder as a finite probabilistic program.
`sampleFromSource` requests exactly 32 bytes once, validates their length and
uses the same little-endian four-word decoder. Short and long reads are
rejected, and reader exceptions propagate. `sample` supplies `IO.getRandomBytes`
as the reader.

The complete IEEE search includes both signed zeros, every finite signed
binary64 value and both infinities. Its overflow boundary is proved to be
`2^1024 - 2^970`. Location/scale transformations are applied to exact rational
cell boundaries before rounding. This implements rounding of the transformed
continuous variable. Valid extreme parameters can produce infinity; every
source word vector is proved to produce a value that is not NaN.

Under the uniform **joint** four-word reference law, the rejected mass is at
most `2^-128`. For every output event, the total decoder's probability and the
rounded reference probability differ by at most `2^-128` in either direction.
The public theorems are `native_failure_two_pow128`, `total_event_upper`,
`total_event_lower`, `total_law_approximation` and
`rounded_law_approximation`. Gaussian-specific theorems identify the exact
Mathlib mean and variance. `distanceCertificate` packages the error contract.

`source_law_approximation` accepts a proved source contract with multiplier
`scale` and slack `slack`, and produces a decoder contract with that same
multiplier and slack `slack + scale * 2^-128`. Individual word marginals are
insufficient for this joint-source result.

`Stochastic.MonotoneCDFCompiler` supplies a reusable compiler from executable
CDF enclosures and a proved probability-integral-transform law. The CDF may
have flat regions. Its rounding proof excludes the countable set of CDF images
of rational cell boundaries using the uniform transform's atomlessness.
The three concrete distribution families instantiate this interface.
`Stochastic.LawApproximation.bind_finite` proves composition through adaptive
finite-output kernels without multiplying the slack by the output cardinality.

The 21 public sampler/compiler/test modules passed strict Lean compilation,
source/export correspondence, Nano 0.4.33 and Lean 4.36's paranoid checker on
2026-12-02. Their archive contains 552 owned logical declarations, a dependency
closure of 56,044 declarations and 684 artifacts.
Four altered output/source/bound/query-cost claims were actually rejected.
This is a scoped logical archive; the final release gate has additional
complete-report, benchmark and platform obligations.

The public executable passed 274 parameterized ticket/IEEE-bit reference cases
(60 Exponential, 107 Gaussian and 107 Laplace), 15 source-reader cases and
parameter constructor checks. These include signed zeros, subnormals,
overflow and extreme parameters. High-precision numerical references are
regressions; the universal law and rounding claims come from the checked Lean
proofs. The reference generator uses exact nearest-even conversion, including
subnormal ties, and independent 320/420-digit agreement.
