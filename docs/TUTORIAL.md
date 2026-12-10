<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Writing and analysing an algorithm

Install the pinned toolchain, run `python3 scripts/cache.py`, and `lake build`.
The examples below are taken from compiled project modules. Import `ProvenChance`
for the full API, or import the individual modules for smaller developments.

## A finite program, one source term

A `Program α` is a finite tree of uniform draws and returns. Its dependent
bounds prevent empty draws. `rand do` expands to Lean's full do notation:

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

The second draw happens only in the first branch. The program has an exact
probability interpreter (`exactProb`), a PMF interpreter (`law`), and a seeded
runner (`run`). Sequencing and deterministic postprocessing agree between these
interpretations. The seeded runner's SplitMix64 choices do not automatically
have the ideal joint law; a statistical correspondence requires the stated
source-law premises. Use the prime-field/native APIs when you need their proved
finite-seed concentration guarantees.

## Expectation reasoning with Std.WP

[TwoCoins.lean](../Stochastic/Examples/TwoCoins.lean) uses the scoped
`Stochastic.Program.Expectation` instance, supplied through PolyFun, and
Lean's `vcgen` tactic. The full compiled proof is:

```lean
open MeasureTheory Std.WP
open scoped ENNReal Stochastic.Program.Expectation
set_option experimental.vcgen true

theorem twoCoins_success :
    ⦃ (1/4 : ℝ≥0∞) ⦄ twoCoins ⦃ fun success => if success then 1 else 0 ⦄ := by
  vcgen [twoCoins]
  simp only [binderNameHint, ExactWPMonad.wp_ite, ExactWPMonad.wp_pure,
    Program.lintegral_uniform_two, Lean.Order.rel_eq_le]
  norm_num
  rw [Program.wp_uniform]
  simp only [Program.lintegral_uniform_two]
  norm_num
  rw [← ENNReal.mul_inv]
  norm_num
  all_goals simp
```

The precondition is a lower bound on the expected success indicator, not a
pointwise assertion that every execution succeeds. `Program.expectationWP_eq`
connects this weakest precondition to integration under the program's actual
PMF. `Examples.twoCoins_law` separately proves the equality to `1/4`.
`StochasticTests.ReviewRepairs.fullSyntax_probability` also verifies matching,
pattern bindings and finite loops in the same notation.

## Symbolic sampling sites

```lean
import ProvenChance

open Stochastic MeasureTheory ProbabilityTheory

def adjacent (n : Nat) : DependentValue ℝ ℝ :=
  dependencies% fun tape => tape n + tape (n+1)

@[simp] theorem adjacent_sites (n : Nat) : (adjacent n).sites = {n, n+1} := by
  simp [adjacent]

example (n : Nat) (μ : Nat → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    IndepFun (adjacent n).realize (DependentValue.sample (n+2)).realize
      (Measure.infinitePi μ) := by
  stoch_independence
```

The macro constructs an evaluator that receives only the inferred coordinates,
together with its measurability proof. Arithmetic disjointness can be discharged
with `simp` and `omega`; `n` need not be a numeral. Passing the whole tape to a
hidden function, deriving an index from a tape read, and shadowing the tape
binder are rejected. Overlapping coordinates do not establish independence.
The tests exercise these rejection cases. `DependentValue.prefixValue` handles
measurable functions of the complete finite history; the SGD freshness theorem
uses this API. `FootprintValue` extends the semantic judgment to possibly
infinite sets, with disjointness proved separately when needed.

## Native numerical guarantees

The native median path converts each decimal input once to a `Budget.Value`
with an exact conversion certificate. `Numeric.InputProfile.checked` validates
the represented range `R`, conversion allowance `c`, and relation to each
original decimal. `profile.setup n` requires positive `n`, exact representation
of `n.toFloat`, and `2*n*R <= maxFinite`.

`Numeric.IEEE.evaluate_roundoff` then proves, for every affine seed, that the
native mean remains finite and differs from the exact original-input reference
by at most `c + (n+1)*2^(-53)*R + 2^(-1075)`. This theorem does not compute an
exact shadow during native sampling. `NativeMedian.population_bound` adds
residue bias and median amplification. Its sufficient precision condition is
`4*(R+c)^2 <= n*epsilon^2/4`; no empirical variance is inserted into a theorem
about a fixed population variance.

```sh
lake exe provenchance median examples/observations.txt --json
lake exe provenchance median examples/observations.txt \
  --stop-sign --checkpoints 4096,8192 --json
```

Replay with the complete reported `--seed-words` vector. A sign conclusion uses
only the estimates and interval radii. Predeclare all checkpoints: adapting the
grid after seeing seed words needs a new simultaneous-event argument.
Decoder rejection is reported without an estimate. The whole-vector uniform
source law is explicit, and an OS request is not a proof of that physical law.

Generate searchable API pages with `python3 scripts/docs.py --serve` and open
`http://127.0.0.1:8000/`. See [OUTPUT.md](OUTPUT.md) for application formats and
[VERIFICATION.md](VERIFICATION.md) for evidence scope.
