<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# The affine quadratic-character counterexample

The cross-prime affine maximal inequality has a negative answer. The complete
18-module finite proof passes strict Lean 4.36.0, both pinned kernels, both
provenance graphs, complete private ownership, all compiled parts, four genuine
false-claim controls and complete offline replay. The public proof is included
in the current 821-module candidate certificate.

The final [program theorem](../Stochastic/Research/AffineQuadraticUnbounded.lean)
and [large-prefix theorem](../Stochastic/Research/QuadraticPrefixUnbounded.lean)
state the result directly.

For every real constant `C` and natural threshold `T`, the final theorem gives
a prime `p > T`, with `p % 8 = 7`, for which

```text
C < E_seed[max_{k ≤ p} |Σ_{j < k} (f(a*j+b) - μ)|²] / (p * Var(f)).
```

Here `f(x) = (1 + χ_p(x))/2`, the expectation uses the complete uniform
two-digit seed `(a,b) ∈ (ZMod p)²`, and `χ_p` is the quadratic character.
The theorem is also stated directly for `PairwiseGenerator.seedProgram`.
The zero slope is included. The already independently certified public
[affine reduction](../Stochastic/Research/AffineQuadratic.lean) proves the
actual mean `μ = 1/2`, variance `(p-1)/(4p)`, and exact normalized expectation
`1 + cyclicAverage/p`.

This is a theorem about the family as `p` varies. It does not claim an
unbounded ratio for one fixed prime or for a fixed finite UInt64 seed space.
It does not supply a sharp fixed-prime optimum or an optimal asymptotic
boundary for every pairwise-independent sequence.
The result proves existence. It does not supply an efficient prime search or
a quantitative lower-growth rate.

The existence proof uses finite identities and Mathlib's proved Dirichlet
theorem. It does not assume a theorem asserting large character sums.

1. Choose `m > 0` with harmonic number `H_m > 8πA`. Dirichlet's theorem
   gives a prime beyond any requested threshold and `6m`, congruent to
   `-1` modulo `8(2m)!`. Quadratic reciprocity and multiplicativity show
   `χ_p(n) = 1` for every `1 ≤ n ≤ 2m`.
2. On `ZMod p`, the finite Fejér kernel of interval length `2m` is
   nonnegative and has total mass one. Its Fourier coefficients are exact
   oriented-pair counts divided by `2m`.
3. Fourier inversion gives a mean-zero real potential `u` satisfying
   `u(x+1)-u(x)=χ_p(x)`. Its differences reproduce the actual finite
   character prefixes, including prefixes beyond a complete period.
4. The quadratic Gauss sum is purely imaginary and has norm `√p`.
   Pairing the positive and negative frequencies gives the exact
   cotangent expansion of the Fejér average of `u`.
5. For `0 < x ≤ π/3`, `cot(x) ≥ 1/(2x)`. The first `m` frequencies
   therefore imply that the average's norm is at least
   `√p H_m/(4π)`. Positivity of the kernel and the zero mean of `u`
   bound the same norm by twice the actual character-prefix maximum.
   Hence that maximum exceeds `A√p`.
6. The complete affine-seed maximal lower bound transfers this result
   to the normalized expected maximum and to the program expectation.

The sealed cohort registry, strict compilation receipts and negative-control
preflight are retained under `.lake/affine-quadratic-analytic-*`. The four
controls reject a forged zero kernel mass, zero Gauss variance, zero diagonal
pair count, and a bound of one on a selected affine counterexample whose
ratio is proved greater than one.

[Lamzouri's large quadratic-character results](https://arxiv.org/abs/2212.03227)
remain relevant prior art. This finite proof does not formalize his sharper
asymptotic distribution theorem or claim the underlying mathematical
counterexample as a new discovery.
