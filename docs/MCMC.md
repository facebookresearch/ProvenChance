<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Exact finite-state MCMC and sparse path coupling

Import `ProvenChance` or `Stochastic.MCMC`. The public library connects checked
rational kernels, cached exact DDG categorical sampling, retained byte-source
buffers, and mathematical laws. Preparation rejects invalid profiles before
reading entropy. Rational weights describe the stored kernel exactly.

## Coupling from the past

`Stochastic.CFTP.prepare` accepts random-map weights, finite state maps, a
stationary distribution, categorical fuel and a backward-map budget. It
checks exact stationarity and a strictly positive one-step coalescence
probability.
The supported random-map family must assign positive probability to at least
one constant map, and the stationary law `π` is supplied and checked.
Resource checks cover state/choice counts, kernel-check work, fuel, map budget,
total bits and complete source words.

The backward composition order is part of the proof and native reference
checks. The bounded interpreter returns `none` on exhaustion. Its executable
rational all-event error bound is
`min 1 (budget * (choices - 1) / 2^fuel + q^budget)`, where `q` is the exact
checked noncoalescence mass. Word-source law errors transfer to the whole
output event; reader failures remain IO errors.

`Plan.unbounded_law` proves the exact stationary output law of the actual
unbounded cached-DDG loop under the fair-bit product measure. Almost-sure
categorical termination, finite meeting, and freshness at adaptive consumed
positions are proved. The unbounded loop does not insert an arbitrary result
on divergence. `Plan.executedUnboundedBitCost_entropy_bound` proves expected
actual bit consumption strictly below `(H + 2) / (1 - q)`, where `H` is the
cached categorical entropy. Its stopping-cost proof derives the required
past/fresh-bit independence instead of assuming a stopping-time factorization.

## Sparse path coupling

`Stochastic.FiniteCoupling.PathPlan.prepareData` checks exact row laws, a
separated rational metric, triangle inequalities, sparse edge couplings,
shortest paths, and a contraction rate strictly below one. Coupling gluing
handles zero intermediate probability without division by zero. The resulting
joint law has both exact transition marginals and the proved metric cost.
The cached DDG pair sampler retains explicit finite-fuel exhaustion.

`StationaryPathPlan.prepare` checks the supplied stationary vector against the
actual transition matrix. `StationaryPathPlan.mixing` bounds every finite
output event after `n` transitions by
`r^n * E[distance(X0,Y0)]`, using the exact product coupling of the initial and
stationary laws. Stationarity and contraction are admitted only through the
checked prepared data; there is no unverified mixing assertion in the profile.

## Certification and independent execution

The public MCMC scope contains 62 roots and 1,304 owned logical declarations.
Nanoda and Lean 4.36's paranoid kernel both passed its complete export, both
provenance graphs, all compiled parts, full private coverage, and twelve genuine
false-claim controls.

The current whole library has 663 modules and 17,307 owned logical declarations,
with all 62 native groups passing under the same source and executable hashes.
MCMC contributes 1,806 exact fixture/error cases, including successive retained
buffer calls and checked stationary matrix powers. Five independent Python
`Fraction` generators reproduce the archived fixture bytes:

```sh
python3 scripts/cftp_reference.py --output /tmp/cftp-reference.json
python3 scripts/cftp_buffer_reference.py --output /tmp/cftp-buffer-reference.json
python3 scripts/cftp_unbounded_reference.py --output /tmp/cftp-unbounded-reference.json
python3 scripts/path_coupling_reference.py --output /tmp/path-reference.json
python3 scripts/path_stationary_reference.py --profiles scripts/finite-path-fixtures.json --output /tmp/path-stationary-reference.json
lake exe stochastic_tests --benchmark mcmc
```

Generators refuse to overwrite an existing output. Logical certificates check
Lean terms and arithmetic models; they do not establish a physical reader's
bit law or eliminate compiler and hardware trust. See
[the verification model](VERIFICATION.md).

The actual lagged-chain unbiased estimator passed a separate private certificate
covering 62 roots and 1,197 owned declarations, with full private coverage, both
independent kernels, both provenance checks and four false-claim controls.
All 768 exact native fixtures passed three successive
executions through both buffered IO and the optional stream, together with
fourteen invalid-input/reader cases. The proved execution bridge derives
almost-sure termination, integrability and exact stationary expectation from
the checked path coupling. Public integration, the full 663-module gate, all 62 native groups and both
public offline replays passed.
