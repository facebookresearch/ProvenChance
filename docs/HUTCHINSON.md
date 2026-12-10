<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Hutchinson trace estimation

`Stochastic.Hutchinson` estimates the trace of a rational linear operator with
native four-wise Rademacher probes. Import `ProvenChance`, construct a
`Hutchinson.Operator n`, and call `Hutchinson.sample` with two `Seed64` source
words or `Hutchinson.estimate rows` with `2*rows` words. The output is an exact
`Rat`. The dimension proof requires `n ≤ 2^32`.

An operator contains an executable `apply : Vector ℚ n → Vector ℚ n`, its
specification matrix, and a proof that `apply` implements matrix-vector
multiplication. `Operator.dense` constructs one from a matrix;
`Operator.sparse` constructs one from sparse rows. Duplicate sparse entries
and zeros contribute exactly their stated sums. A probe executes `apply` once
and computes `vᵀ A v`. `Operator.iterated operator steps` runs repeated
matrix-vector products and proves matrix semantics `A^steps`, without evaluating
a dense matrix power in the executable path. This permits sparse trace-power
estimation and other proved linear operators.

For the real cast of any such matrix, `unbiased` proves mean `trace A`.
`variance_energy` proves the exact variance

```text
V(A) = 1/2 * sum_{i != j} (Aij + Aji)^2.
```

The sum is over ordered pairs. For symmetric `A`, this becomes
`2 * sum_{i != j} Aij^2`; that specialization must not be used for an arbitrary
nonsymmetric operator. The general bound is `V(A) ≤ 2*sum_{i != j} Aij^2`.
`sample_cast` identifies the actual rational output with the analyzed real
quadratic form for every source, independently of its probability law.

For positive `rows`, `estimate_unbiased` and `estimate_variance` prove mean
`trace A` and variance `V(A)/rows`. `absolute_error` bounds the probability of
absolute error at least positive `epsilon` by
`V(A)/(rows*epsilon^2)`. The ideal law is uniform on the **whole word vector**;
the block-codec theorem derives independent two-word probe keys from that
law. Four-wise signs suffice within each probe. An operator chosen using the
same source is outside these fixed-operator statements.

`source_absolute_error` transfers the actual executed error event to any
source with an all-event `LawApproximation` certificate, yielding
`min 1 (scale*V(A)/(rows*epsilon^2) + slack)`. Uniform individual word marginals
alone do not supply the joint law, and a fixed seed does not supply a random
ensemble. Zero rows execute to zero; the statistical mean and variance results
explicitly require a positive row count.

The public fixture uses a nonsymmetric sparse 3×3 matrix with trace 12 and
variance 86. Its actual two-zero-word probe returns 10 because the source codec
first applies the proved SplitMix permutation. Exact native output, a
three-step power probe and a three-row estimate are kernel checked. The
ahead-of-time runtime suite also compares independent rational references for
several keys and powers, a zero-dimensional operator and a 64-coordinate sparse
cyclic operator. These checks are included in the 40 runtime groups.

The six public Hutchinson modules, their logical fixtures and the native
53-bit/deterministic-categorical proofs form a ten-module checkpoint with
227 owned declarations and a 46,150-declaration dependency closure. Both
independent kernels, both source/export graphs, five false-claim controls and
public offline kernel replay pass.

Exact rational execution does not establish floating-point conformance for a
user-supplied Float operator. That requires a separate numerical contract.
