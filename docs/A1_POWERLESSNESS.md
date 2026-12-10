<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Canonical limits on later supermartingale gains

The canonical A1 theorem and its counterexamples are now formalized in
[LimitedTesting.lean](../Stochastic/Research/LimitedTesting.lean) and
[AffineTesting.lean](../Stochastic/Research/AffineTesting.lean). They pass
Lean 4.36.0, including the edge cases tested in
[LimitedResearch.lean](../StochasticTests/LimitedResearch.lean). The current
821-module candidate certificate covers these sources with both pinned kernels,
both provenance graphs, complete private ownership and all compiled parts.
Complete current native macOS and clean Ubuntu arm64 gates also pass.
No priority or independent expert-approval claim is made.

## Exact null and theorem

Fix `k >= 1` and `0 < mu < 1`. `MeanOnlyNull k mu P` is the class of probability
laws on real sequences with each coordinate almost surely in `[0,1]`, each
coordinate mean `mu`, and joint independence on every tuple of at most `k`
distinct indices. Marginals may differ. Square integrability of coordinates
is derived from boundedness.

At time `n`, the canonical filtration observes exactly the first `n`
coordinates. Fix common finite-valued functions
`M_n : (Fin n -> Real) -> Real`. If their canonical process is a
supermartingale under **every** law in this null, then
`no_later_increase` proves

```text
M_(n+1)(v,x) <= M_n(v)
```

for every `n >= k`, `v in [0,1]^n`, and `x in [0,1]`. Nonnegativity of `M`
is unnecessary for this stronger theorem. The supermartingale hypothesis
supplies its integrability and adaptedness under each law.

The functions must be common to the entire null. Separately chosen almost
everywhere versions under different measures do not supply a shared value
at every history. The theorem does not apply to a smaller null with a fixed
marginal law or a fixed affine population.

## Construct a null law that forces an arbitrary history

Set `N = n+1` and `a = (v,x)`. `exists_large_prime` produces an odd prime `q`
with `N+k <= q`, `q*mu > 1`, and `q*(1-mu) > 1`. This uses the unboundedness of
primes and the Archimedean property, with no assumed prime-existence oracle.

For each target coordinate `a_j`, let

```text
w_j = (q*mu - a_j)/(q-1)
d_j = min(w_j,1-w_j)/2                          if w_j = a_j
      min(w_j,1-w_j,abs(w_j-a_j))/2            otherwise
r(u) = (2*val(u)-q)/q
```

`meanAtom` constructs `g_j(0)=a_j` and
`g_j(u)=w_j+d_j*r(u)` for nonzero `u`. It proves that all outputs lie in
`[0,1]`, the field average is `mu`, and the target value has the unique
preimage zero. For nonzero `u`, `-1 < r(u) < 1`; oddness of `q` makes
`r(u)` nonzero. Their ranks sum to zero, giving the required mean. This
handles endpoints, ties, and `a_j=mu`; global injectivity is unnecessary.

Draw a uniform vector of `k` field coefficients and set

```text
Q_s(t) = sum_(r<k) s_r*t^r
X_j = g_j(Q_s(j))     for j < N
X_j = mu             for j >= N.
```

The tail is constant. A constant is independent of any other variables, so
this gives an actual infinite sequence without recycling random field
values. `forcedLaw_null` proves all null fields, including independence of
**every** selected tuple of at most `k` coordinates, with arbitrary tail
indices. `PolynomialGenerator.limited_tuple_law` and `independent_tuple`
supply the interpolation-based evaluation laws.

Let `H` be the event that the first `n` coordinates equal `v`.
`forcedSequence_prefix_iff_zero` proves

```text
H = {zero coefficient vector},     P(H) = q^(-k) > 0.
```

The first `k` observations force `k` distinct polynomial evaluations to be
zero; injectivity of the square interpolation map forces every coefficient
to be zero. Zero coefficients produce the desired full prefix and next
observation. The history event is measurable in the time-`n` filtration.

## Use the positive atom

The proof applies the actual Mathlib `Supermartingale.setIntegral_le`
inequality on `H`. Mapping the finite source law back to its coefficient
space reduces both set integrals to a singleton integral. The integrands
are respectively `M_(n+1)(v,x)` and `M_n(v)`. Their common mass is strictly
positive, so cancellation proves the pointwise inequality. The proof never
selects a conditional-expectation version at a null history.

## The stronger powerlessness claim is false

For `0 <= lambda <= 1/mu`, the process

```text
B_0 = 1
B_n = 1 + lambda*(X_0-mu)      for n >= 1
```

is a nonnegative martingale under every law in the null. Its validity needs
only the first coordinate's mean and boundedness. The library proves its
adaptedness, integrability, mean, full martingale property and nonnegativity
as `firstStepBet_*`. Under a constant-sequence alternative with larger mean
and `lambda > 0`, `firstStepBet_alternative_power` proves that its expected
value exceeds one. Thus universal validity prevents later increases after
`k`; it does not eliminate all testing power.

The proposed affine-null extension is also false. The observation-based
full-cycle process in `AffineTesting` is one before the full cycle and zero
thereafter under every affine population with the null mean.
`null_supermartingale` proves its full supermartingale property, even for any
filtration on the seed space. For `p=3`, population `g(j)=j/4`, null mean
`1/2`, and the uniform affine seed law, `alternative_expected_value` proves
that its terminal expectation is `4/3`, above its preceding value one.
The permutation and no-false-alarm properties are formalized as well.

These are corrections to the supplied frontier statements. Independent
mathematical and originality review remains distinct from kernel checking.
