-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Exact
public import Stochastic.Law

@[expose] public section

/-! # Correctness of the exact probability interpreter -/

namespace Stochastic.Program

universe u

open scoped BigOperators

variable {α : Type u}

/-- Computed rational probabilities equal the ideal law's event probabilities.
`toOuterMeasure` makes the statement applicable to every decidable event,
without imposing a measurable-space structure on the result type. -/
theorem exactProb_correct (p : Program α) (event : α → Bool) :
    (p.exactProb event : ENNReal) = p.law.toOuterMeasure {a | event a = true} := by
  induction p with
  | pure a =>
      cases h : event a <;> simp [exactProb, h, ← ENNReal.coe_nnratCast]
  | draw n hn next ih =>
      calc
        ((Program.draw n hn next).exactProb event : ENNReal) =
            (∑ i : Fin n, ((next i).exactProb event : ENNReal)) / (n : ENNReal) := by
          rw [exactProb, ← ENNReal.coe_nnratCast, NNRat.cast_div, NNRat.cast_natCast,
            ENNReal.coe_div (Nat.cast_ne_zero.mpr hn.ne'), NNRat.cast_sum,
            ENNReal.ofNNReal_finsetSum]
          rfl
        _ = ∑ i : Fin n, (n : ENNReal)⁻¹ * (next i).law.toOuterMeasure {a | event a = true} := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [ih i, mul_comm]
        _ = (Program.draw n hn next).law.toOuterMeasure {a | event a = true} := by
          simp only [law_draw, PMF.toOuterMeasure_bind_apply, tsum_fintype, uniformLaw_apply]

end Stochastic.Program
