-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Program
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.NNRat
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.NNRat.BigOperators
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Executable exact probabilities

This interpreter enumerates the branches of a finite program. Its cost can be
exponential, so it is intended for inspecting small programs.
-/

namespace Stochastic.Program

universe u

open scoped BigOperators

variable {α : Type u}

/-- Compute the probability of a decidable event using exact rational arithmetic. -/
def exactProb (p : Program α) (event : α → Bool) : ℚ≥0 :=
  match p with
  | .pure a => if event a then 1 else 0
  | .draw n _ next => (∑ i : Fin n, exactProb (next i) event) / n

@[simp] theorem exactProb_true (p : Program α) : p.exactProb (fun _ => true) = 1 := by
  induction p with
  | pure a => rfl
  | draw n hn next ih =>
      simp [exactProb, ih, Nat.cast_ne_zero.mpr hn.ne']

@[simp] theorem exactProb_false (p : Program α) : p.exactProb (fun _ => false) = 0 := by
  induction p with
  | pure a => rfl
  | draw n hn next ih => simp [exactProb, ih]

/-- Exact probabilities are always between zero and one. -/
theorem exactProb_le_one (p : Program α) (event : α → Bool) : p.exactProb event ≤ 1 := by
  induction p with
  | pure a => cases h : event a <;> simp [exactProb, h]
  | draw n hn next ih =>
      rw [exactProb, div_le_iff₀ (Nat.cast_pos.mpr hn)]
      calc
        (∑ i : Fin n, (next i).exactProb event) ≤ ∑ _i : Fin n, (1 : ℚ≥0) :=
          Finset.sum_le_sum (fun i _ => ih i)
        _ = 1 * (n : ℚ≥0) := by simp

end Stochastic.Program
