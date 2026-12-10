<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Design and mathematical contracts

ProvenChance connects several interpretations through explicit theorems. The
finite program language has one source term with law, exact-probability and
execution interpreters. Continuous `Probability` terms are noncomputable;
implementations require an explicit sampler/coupling or correspondence proof.
`compiled%` packages that proof obligation rather than deriving a compiler.

## Layers

| Layer | Main modules | Contract |
| --- | --- | --- |
| Finite programs | `Program`, `Law`, `ExactLaw`, `ProgramLogic` | Lawful sequencing, exact probabilities, PolyFun/Std.WP expectation interpretation |
| Continuous models | `Probability`, `Transition`, `Trajectory`, `Conditional` | Measurable kernels, laws and a.e. conditional distributions |
| Provenance | `Dependency`, `Dependency.Inference`, `Dependency.Symbolic`, `Tape` | Restricted measurable evaluators; disjoint coordinate independence under product measures |
| Traces | `Trace` | Instrumentation, erasure, state/result preservation and consecutive draw sites; no inferred dependency graph |
| Seeded generators | `Seed64`, `Pairwise`, `Polynomial`, `FieldSeeds`, `EntropyVector` | Exact preimage/joint laws, field horizons, whole-vector entropy codec and failure mass |
| Source transfer | `Approximation`, `SparseLaw`, `SeedLaw` | All-event dominance, composition, selection denominators, optimal sparse slack |
| Native arithmetic | `Numeric.IEEE`, `Apriori`, `AprioriMean`, `InputProfile` | FloatLib binary64 model, input conversion and all-seed forward-error plans |
| Native algorithms | `NativeMedian`, `NativePopulation`, `NativeGrid`, `Algorithms.Freivalds` | Actual executable functions with numerical/statistical bounds |
| Analysis | Concentration, stopping, optimization, `Statistics.Menshov` | Explicit ideal-law or finite-seed hypotheses; no silent law transfer |
| Certification | `Verification`, `StochasticTools`, Python scripts | Independent term checks, frozen contracts, source/export comparison, model-vs-native witnesses |

## Native mean and median

Input preflight produces a fixed profile from decimal data. It computes input
conversion errors and ranges, not the full-population answer. A count-specific
plan ties its range/conversion fields to that profile and checks overflow and
count representation before requesting entropy. FloatLib's forward-summation
bound proves finiteness and error for all accepted plans. The numerical radius
is `c+(n+1)*u*R+underflow`; its sample-count dependence is explicit.

Each median block decodes a different UInt64 word into two field digits. Under
the whole uniform word-vector law, normalized successful decoding gives IID
field blocks. Each block's affine samples are pairwise independent within its
field horizon. The range-based Chebyshev condition gives bad probability at
most `1/4`; median amplification gives the executable rational bound `(8/9)^B`.
The finite dataset's residue bias is at most `2*rows*(R+c)/p`. Decoder failure is
`1-(p²/2^64)^B`. The joint successful-error event and the failure event are
separate; neither is silently discarded or replaced by a seed.

The sign rule stops at the first interval excluding zero on a predeclared
checkpoint grid. A finite union bound proves simultaneous validity and the
actual returned sign bound. Checkpoint estimates can be dependent. This does
not provide an infinite-time confidence sequence for a single affine stream.

## Other numerical paths

The older exact-shadow path computes exact rational and Float results together,
then reports their discrepancy, with exact fallback for nonfinite output. Its
guarantee is pointwise numerical correspondence, even for a poor Float output.
The older guarded `Budget` path checks local allowances and may fail; success
error bounds do not control that failure. `divideExact` requires a nonzero
decoded divisor and does not check a zero divisor radius.

Gaussian table theorems apply to supplied certified tables. `PartialSampler`
requires nonnegative error and a failure allowance, preventing negative-radius
or silently always-failing successful-output contracts. The default table's
1,024 brackets and uncovered count are native regression facts, not a theorem
that evaluates that particular table. Separate exact IEEE uniform samplers
and the [parameterized continuous samplers](PARAMETERIZED_SAMPLERS.md) now
cover full binary64 rounding, with explicit finite-ticket failure and
all-event law-error budgets.

## Analysis and scope

Symbolic freshness is used in the library's SGD conditional analysis. Product
measure independence does not establish independence for arbitrary PRNG streams.
`Sampler.iterate` certifies a specified final-state law, not the entire joint
trajectory; conditional-law equalities hold almost everywhere.

The older globally bounded second-moment optimization contract excludes
quadratics on an unbounded domain. `SmoothVarianceOracle` instead bounds noise
variance relative to the gradient and proves variable-step weighted stationarity;
`QuadraticVariance.model` instantiates it with unbounded gradients. Constant-step
randomized-iterate theorems remain constant-step. The older nonconvex example
has gradients tending to zero at infinity, so small gradient need not mean
proximity to its finite critical point.
