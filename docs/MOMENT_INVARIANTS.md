<!-- # (c) Meta Platforms, Inc. and affiliates. -->
# Symbolic moment invariants

A moment certificate supplies polynomial observables and a rational recurrence matrix. The library checks every row as a polynomial identity. Acceptance proves the identity for every rational state, then proves the recurrence for the law of the actual finite program at every iteration count. A finite set of test states does not validate a certificate.

This complete example imports `ProvenChance` and checks the first two moments of a symmetric random walk. The basis is `1, x, x²`; the matrix preserves the first two entries and adds one to the second moment at each step.

```lean
import ProvenChance
set_option maxHeartbeats 1000000
namespace MomentTutorial
open Stochastic Stochastic.MomentInvariantPolynomial
open scoped BigOperators

def walk : Transition 1 where
  choices := 2
  positive := by decide
  update choice _ := coordinate 0 ++ constant (if choice.val = 0 then 1 else -1)

def moments : Recurrence 1 3 where
  basis i := power (coordinate 0) i.val
  matrix row column := if row = column then 1 else if row.val = 2 ∧ column.val = 0 then 1 else 0

theorem checked : moments.check walk = true := by
  with_unfolding_all decide

theorem all_steps (n : Nat) (initial : Fin 1 → ℚ) (index : Fin 3) :
    (walk.iterate n initial).rationalExpect (value (moments.basis index)) =
      moments.predict n (fun i => value (moments.basis i) initial) index :=
  moments.iterate_expect walk checked n initial index

end MomentTutorial
```

`moments.iterate_integral` states the corresponding real-valued integral over the program law. `Transition.program` makes an actual finite uniform choice; `Transition.iterate` uses chronological program binds. `Recurrence.predictVector` stores each rational moment vector before the next update, so it can evaluate long recurrences without retaining function closures.

The public native suite checks three systems: a walk through degree six, a coupled affine two-dimensional system through total degree four, and a nonlinear update storing the previous square. Its 48 fixtures check exact rational moments, actual SplitMix outputs and final seed state, and an independent chronological choice replay. Nine changed certificates and six source/fuel failures are rejected. One walk fixture evaluates the sixth moment at 1,000 steps.

The theorem concerns the finite program's mathematical uniform-choice law. Executing it with SplitMix is covered by the separately checked execution correspondence and stated generator law; the moment theorem does not identify dependent generator choices with IID choices.

Six public moment/benchmark roots passed both independent kernels for 248 owned declarations and 31,250 closure declarations, both provenance graphs, and four actual false-claim controls. [RandAlgBench](RANDALG_BENCHMARKS.md) compares paired proof elaborations on identical exported types.
