<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# ProvenChance Lean : Checked guarantees for executed randomized algorithms

[![ProvenChance verification](https://github.com/facebookresearch/ProvenChance/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/facebookresearch/ProvenChance/actions/workflows/lean.yml)
[![macOS gate](https://img.shields.io/github/check-runs/facebookresearch/ProvenChance/main?nameFilter=macos&label=macOS%20gate)](https://github.com/facebookresearch/ProvenChance/actions/workflows/lean.yml)
[![Ubuntu Docker gate](https://img.shields.io/github/check-runs/facebookresearch/ProvenChance/main?nameFilter=ubuntu-docker&label=Ubuntu%20Docker%20gate)](https://github.com/facebookresearch/ProvenChance/actions/workflows/lean.yml)

ProvenChance connects executable randomized algorithms to their probability laws,
numerical error bounds and statistical guarantees in **Lean 4.36.0**. It combines
finite probabilistic programs, exact seeded joint laws, source-law transfer,
measurability obligation tracking, symbolic freshness and history-dependent
conditional-law extraction, and native binary64 execution.
The package and executable are `provenchance`; the public import is `ProvenChance`.

## What ProvenChance does

ProvenChance is a library for randomized algorithms, written in Lean 4, a
programming language that can also check mathematical proofs. It proves what
those algorithms are supposed to do, and it ties those proofs to the code that
actually runs.

Randomness is everywhere in computing. Sketches summarize huge data streams in
a few kilobytes. Stochastic rounding keeps low-precision arithmetic unbiased on
average. Gumbel sampling and speculative decoding shape how language models
write, and watermark detectors try to spot machine-written text. Each method
comes with a promise, such as "the estimate is within 1% of the truth with 99%
probability." The promise usually lives in a paper, the code lives somewhere
else, and nothing checks that the two agree.

ProvenChance brings them together. You write an algorithm as an ordinary Lean
program and use the library to prove which probability distribution it
produces, how large its numerical error can be, and which statistical
guarantees hold. Many of these proofs are about the computer's real 64-bit
floating-point arithmetic and the random words a seed actually produces, not
idealized real numbers. The same definitions are compiled into a native
command-line tool, `provenchance`. A recorded run of that tool can be turned
into a Lean proof that the proved model gives exactly the same result, checked
by two independent proof checkers: Lean's kernel and nanoda.

The library covers count-min and count sketches, stochastic rounding,
Gaussian, Laplace, exponential and categorical samplers, Gumbel sampling,
speculative decoding, LLM watermarks, randomized smoothing, exact Markov chain
sampling, stochastic gradient descent, and confidence bounds that stay valid
whenever you stop sampling. Proof-producing tactics take care of routine side
conditions such as measurability and leave anything they cannot prove as a
named goal.

The rules are strict. There is no `sorry` and no custom axiom. Both proof
checkers check every declaration the project owns, and frozen contracts flag
any later change to a public theorem statement or command-line definition.

If you build or study randomized algorithms, ProvenChance shows how guarantees
can travel with your code from the theorem to the binary you run.

This library was assisted by Meta's Muse series model for authoring and review.

The v0 candidate has passed separate complete macOS and clean
Ubuntu ARM64 gates.

## First machine-checked results
We also add first full formalization of several
problems below. Most of the mathematics is already published; what is new is the machine-checked proof.

- **Four-wise maximal inequality.** `E[max_k S_k²] ≤ 66·ΣE[X_i²]` for centered,
  finite-variance, four-wise independent variables. This is Narayanan's theorem,
  stated there with an unspecified constant
  ([source](Stochastic/Statistics/LimitedMaximal.lean)).
- **Paley-type character sums.** An unconditional proof that
  `max_k |Σ_{j<k} (j/p)| / √p` is unbounded over primes `p ≡ 7 (mod 8)`, and
  hence that pairwise-independent affine seeds have unbounded normalized
  expected maxima. A concurrent Lean proof of Paley's stronger rate assumes GRH
  ([proof and scope](docs/AFFINE_QUADRATIC_UNBOUNDED.md)).
- **IEEE uniform sampling.** Executable binary64 samplers have exactly the law
  of a uniform real in `[0,1)` rounded down, or rounded to nearest-even,
  subnormals included. Every bounded-depth fair-coin program uses at least its
  output entropy in expected flips, and the round-down sampler attains this at
  `54 − 2^-1021` flips. Exact total-variation and Kolmogorov distances of the
  usual 53-bit grid sampler are also proved
  ([source](Stochastic/Sampling/IEEEUniform.lean)).
- **Continuous binary64 samplers.** Executed Exponential, Gaussian and Laplace
  samplers with rational parameters are within `2^-128` of the IEEE-rounded
  continuous law on every event ([API](docs/PARAMETERIZED_SAMPLERS.md)).
- **LLM watermark detection.** For every fixed text, an executable detector's
  binary64 p-value satisfies `P(p ≤ α) ≤ α` under an idealized random key
  ([detectors](docs/WATERMARKS.md)).
- **Seeded stochastic rounding.** Moment and tail bounds when the rounding bits
  come from a seeded k-wise independent hash, and counterexamples showing that
  pairwise and k-wise independent bits bias recursive binary64 summation
  ([source](Stochastic/Randomness/NativeSRBounds.lean)).

The [smoothing certifier](docs/PIXEL_SMOOTHING_AND_SHARED_KEYS.md) and the
[coupling-from-the-past sampler](docs/MCMC.md) are, as far as we found, the
first with machine-checked guarantees about the executed code. Their underlying
theorems were formalized earlier in other Lean projects.


## Build and verify

Install [elan](https://github.com/leanprover/elan). Lean, Mathlib, FloatLib,
PolyFun and transitive dependencies are pinned.

```sh
python3 scripts/cache.py
lake build
python3 scripts/check.py --quick
```

The full gate checks every owned logical declaration, including unused private
declarations and its complete dependency closure, with both kernels. It also
checks both source/export provenance graphs, all three compiled module parts,
the preserved predecessor contract baselines with exact recorded review repairs,
all named public library theorems and public CLI definitions, genuine
false-claim controls and native execution witnesses. Written theorem-command counts are reported separately from environment
theorem counts, which include compiler-generated declarations.
Frozen contracts detect later changes; they do not establish that a theorem's
statement describes the intended algorithm. The repaired release's exact counts
are recorded with its fresh certificate.

```sh
python3 scripts/check.py
python3 scripts/bench.py
python3 scripts/randalg_bench.py --output .lake/randalgbench-fresh.json
```

The axiom allowlist is exactly `propext`, `Classical.choice` and `Quot.sound`.
Project proofs contain no `sorry`, custom axioms or `native_decide`.
Hash-pinned Python dependencies serve validation; the library and CLI have no
Python runtime dependency. [AUTOMATION.md](docs/AUTOMATION.md) explains the proof-producing tactics and
state-dependent kernels. [VERIFICATION.md](docs/VERIFICATION.md) distinguishes
logical certification, native observations and remaining compiler/hardware trust.

The included Ubuntu 24.04 Docker workflow builds a clean source snapshot and
runs the full gate with verification networking disabled:

```sh
python3 scripts/docker.py --platform linux/arm64 --cpus 2 --memory 6g
```

Use `linux/amd64` with a suitable engine.
[DOCKER.md](docs/DOCKER.md) explains the reusable library image.

## Run an algorithm

```sh
lake exe provenchance median examples/observations.txt --json
lake exe provenchance median examples/observations.txt \
  --stop-sign --checkpoints 4096,8192 --json
lake exe provenchance anytime-even examples/observations.txt \
  --moment 6 --samples 262144 --json
lake exe provenchance matrix-check examples/matrix-product-4.txt --dimension 4 --json
lake exe provenchance certify matrix-check examples/matrix-product-4.txt --dimension 4 --json
lake exe provenchance sr-vector examples/sr-vector.txt \
  --moment 4 --threshold 1/10000000000000 --seed-words 18446744073709551615,17 --json
lake exe provenchance categorical examples/categorical-weights.txt --samples 1000 --json
```

`median` estimates the population **mean** by taking the median of sampled block
means. It uses a priori arithmetic and finiteness plans. Its intervals include
input-conversion, residue and round-off allowances; statistical probabilities
assume the exact uniform joint word-vector law. `anytime` and `anytime-even`
cover every prefix of their declared horizon. `matrix-check` evaluates `A(B r)`
and `C r` without computing `A*B`; it certifies equality over its prime field.
`certify` computes the full modular product once to label trial failures,
then adds exact rational Clopper–Pearson trial certification.

`sr-vector` returns the actual stored rounded vector with proved finite-word
drift and centered even-moment/tail bounds. `categorical` samples the exact
normalized stored binary64 weights; exhaustion is an ordinary reported outcome.
Use `--seed-words` for replay. [OUTPUT.md](docs/OUTPUT.md) documents schemas,
resource limits and failure outcomes. Older `mean` and `sgd` commands are
diagnostic comparison tools with exact-shadow overhead.

## Write and prove the same program

```lean
import ProvenChance

open Stochastic

def twoCoins : Program Bool := rand do
  let first ← sample[2]
  if first.val = 0 then
    let second ← sample[2]
    return decide (second.val = 0)
  else
    return false
```

The finite program has execution, exact-law, PMF and expectation interpreters.
[TwoCoins.lean](Stochastic/Examples/TwoCoins.lean) proves probability `1/4`
through PolyFun, `Std.WP` and `vcgen`, as well as exact-law equality.
[TUTORIAL.md](docs/TUTORIAL.md) covers notation, measurability, symbolic
freshness and numerical preflight. [Continuous algorithms](docs/CONTINUOUS_ALGORITHMS.md)
share one definition for adaptive distribution tags, rounded reference laws,
checked replay, byte-source execution and draw-budget law-error composition.

```sh
python3 scripts/docs.py --serve
```

This builds pinned doc-gen4 API pages with portable source links and serves
them at `http://127.0.0.1:8000/`.

## Research contributions and library APIs

| Development | Proved result and executable connection |
| --- | --- |
| Seeded anytime statistics | Orthogonal Rademacher–Menshov and four-wise finite-variance maximal bounds; higher-even-moment polynomial transfer; actual all-prefix stopping |
| Affine maximal counterexample | Complete finite Dirichlet/reciprocity/Fejér/Gauss proof of unbounded normalized expected maxima across primes, stated directly for the complete affine seed program; [proof and scope](docs/AFFINE_QUADRATIC_UNBOUNDED.md) |
| Cyclic oscillation reduction | For a zero-sum periodic sequence, every rotation's squared maximal prefix sum is within a factor of four of the original in both directions, mechanizing the cyclic-oscillation reduction; [source](Stochastic/Research/CyclicOscillation.lean) |
| Limited-independence testing | Pointwise non-increase after `k` under the full mean-only null; explicit retained first-step power and an affine-null counterexample; [precise statements](docs/A1_POWERLESSNESS.md) |
| Three-wise LIL counterexample | A concrete all-time three-wise independent Rademacher sequence whose partial sums exceed every fixed multiple of the LIL width at arbitrarily late times with probability one; the strength-three Rao bound (at least `2n` seeds for `n` outputs, hence `k+1` seed bits for `2^k` outputs) is attained by the executable Walsh construction; [LIL](Stochastic/Analysis/Walsh/LIL.lean), [seed bound](Stochastic/Randomness/SeedThreeCapacity.lean) |
| IEEE sampling | Exact round-down/nearest-even uniform pushforwards, sharp discrepancy from the 53-bit grid and optimal round-down query cost among bounded-depth fair-coin `BitProgram`s |
| Continuous binary64 samplers | All positive rational Exponential rates and Gaussian/Laplace scales, rational locations, signed zeros and overflow; failure and both all-event errors at most `2^-128`; [parameterized API](docs/PARAMETERIZED_SAMPLERS.md) |
| Binary64 differential privacy | Concrete Laplace and Gaussian density bounds, exact rounding and total four-word execution; Gaussian Chernoff slack plus `(1+exp(epsilon))*2^-128`; exact conservative Laplace CLI budget and JSON postprocessing for `dp-laplace`; [source](Stochastic/Privacy/), [CLI schema](docs/dp-laplace-output.schema.json) |
| Computational sources | RFC 8439 ChaCha20, checked 256-bit key acquisition, a costed word-program model, PRF/block reductions and `beta + advantage` transfer; complete bfloat16 and prime-field Freivalds failure compilers have charged block-oracle work `126*n + 118` and `60*N^3 + 343*N^2 + 466*N + 52`; finite-seed support obstruction for all-event statistical contracts; [ChaCha20](Stochastic/Randomness/ChaCha20/), [word programs](Stochastic/Randomness/WordCircuit.lean), [source model](Stochastic/Randomness/ComputationalSource.lean), [seed obstruction](Stochastic/Randomness/SeedSupport.lean) |
| Fresh rounding and bfloat16 optimization | Adaptive fresh-bit rounding with arbitrary ticket widths, actual 0–64-bit word-driven binary64 rounding, quarter-gap variance and exponential tails with finite-bit bias; actual bfloat16 quadratic updates and concrete ChaCha transfer; [fresh rounding](Stochastic/Numeric/FreshRounding/), [bfloat16](Stochastic/Optimization/BFloat16/) |
| Categorical blocks | Actual joint block law and cost `n·H ≤ E[C] < n·H+2`, with amortized `H+epsilon`, retained buffers and explicit allocation limits; [API](docs/CATEGORICAL_BLOCKS.md) |
| AI sampling kernels | Actual two-log binary64 Gumbel, deterministic ties, all-label softmax and TV bounds, weighted speculative correction and exact-DDG fallback; [APIs](docs/GUMBEL_AND_SPECULATIVE.md) |
| Watermarking | Executed random-function/polynomial-key detectors, numerical p-value calibration, complete-context and bounded-cache laws, repeated-context and fixed-key counterexamples; [detectors](docs/WATERMARKS.md), [window generation](docs/WINDOW_WATERMARKS.md) |
| Watermark erasures and robustness | Unknown contexts are scored as calibrated erasures before any key is read; a positive shared-key corpus bound; an executed 4,000-token polynomial-key writer whose level-`1/2048` detector misses after any 96 unit edits with probability at most `1/8192`; exact anytime alarms and e-value capital; [erasures](Stochastic/Watermark/Polynomial/Erasure.lean), [anytime and e-values](Stochastic/Watermark/Polynomial/Erasure/), [edit robustness](Stochastic/Watermark/Robust/) |
| Smoothing and shared keys | Actual pixel quantization, centered Gaussian execution, independent pilot selection and returned class/radius guarantee; joint multi-document bounds and query-preserving oracle reductions; [APIs](docs/PIXEL_SMOOTHING_AND_SHARED_KEYS.md) |
| Sketching | Executed AMS, [Hutchinson](docs/HUTCHINSON.md), [Count-Min](docs/COUNT_MIN.md), [CountSketch](docs/COUNT_SKETCH.md) and [polynomial-block median](docs/POLYNOMIAL_MEDIAN.md), with correspondence, exact variance and source-law bounds |
| MCMC | Actual unbounded coupling from the past for a random-map family with positive mass on a constant map and a supplied, checked stationary law; entropy-sensitive bit cost, sparse path coupling and unbiased lagged estimation; [APIs](docs/MCMC.md) |
| General and monotone CFTP | Almost-sure backward coalescence yields the unique stationary law, with no stationary distribution supplied; native monotone sandwich CFTP on interacting cycles avoids enumerating `2^n` states; the cyclic heat-bath output law is exactly the zero-field Ising Gibbs law with coupling `log(2)/2` for `n ≥ 3`; [general](Stochastic/MCMC/CFTP/General.lean), [uniqueness](Stochastic/MCMC/CFTP/GeneralUniqueness.lean), [monotone](Stochastic/MCMC/CFTP/Monotone.lean), [Gibbs law](Stochastic/MCMC/CFTP/Monotone/CycleHeatBath/GibbsLaw.lean) |
| Proof automation | Symbolic finite/infinite footprints, conditional-law rules, sound all-iteration [moment certificates](docs/MOMENT_INVARIANTS.md), and eight identical-type [proof ablations](docs/RANDALG_BENCHMARKS.md) |

## License

Project source is **CC BY-NC 4.0** (Creative Commons
Attribution-NonCommercial 4.0 International). Project headers carry the
owner-specified Meta Platforms, Inc. and affiliates attribution. Code adapted
from Apache-2.0 sources keeps its upstream license. Upstream licenses and
notices remain in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
