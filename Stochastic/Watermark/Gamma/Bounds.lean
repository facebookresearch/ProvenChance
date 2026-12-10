-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Gamma.IntegerTail
public import Stochastic.Watermark.Numeric.ExpEnclosure
@[expose] public section

namespace Stochastic.IntegerGammaBounds
open MeasureTheory Set
open scoped BigOperators

/-- Materialized term and partial sum; each step performs one rational
multiplication and division rather than reevaluating every power/factorial. -/
def terms (n : Nat) (x : ℚ) : ℚ × ℚ :=
  match n with
  | 0 => (1,1)
  | n+1 =>
      let previous := terms n x
      let next := previous.1*x/(n+1)
      (next,previous.2+next)

def polynomial (n : Nat) (x : ℚ) : ℚ := (terms n x).2

theorem terms_first (n : Nat) (x : ℚ) : (terms n x).1 = x^n/(Nat.factorial n : ℚ) := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
      simp only [terms,ih,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have hf : (Nat.factorial n : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hn : (n : ℚ)+1 ≠ 0 := by positivity
      field_simp

theorem polynomial_correct (n : Nat) (x : ℚ) :
    polynomial n x = ∑ k ∈ Finset.range (n+1), x^k/(Nat.factorial k : ℚ) := by
  induction n with
  | zero => simp [polynomial,terms]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      change (terms n x).2+(terms n x).1*x/(n+1)=_
      rw [← polynomial,ih,terms_first]
      rw [pow_succ,Nat.factorial_succ]
      push_cast
      have hf : (Nat.factorial n : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hn : (n : ℚ)+1 ≠ 0 := by positivity
      field_simp

theorem polynomial_cast (n : Nat) (x : ℚ) :
    (polynomial n x : ℝ) = Stochastic.IntegerGamma.tailPolynomial n x := by
  rw [polynomial_correct]
  push_cast
  rfl

theorem polynomial_nonnegative (n : Nat) (x : ℚ) (hx : 0 ≤ x) : 0 ≤ polynomial n x := by
  rw [polynomial_correct]
  exact Finset.sum_nonneg (fun _ _ => div_nonneg (pow_nonneg hx _) (by positivity))

/-- A conservative rational survival bound. Endpoint clipping preserves
soundness; a caller may choose more precision without altering the theorem. -/
def upperTail (n : Nat) (x : ℚ) (count precision : Nat) : ℚ :=
  min 1 ((GeneralExpEnclosure.expBounds x count precision).upper*polynomial n x)

theorem upperTail_nonnegative (n : Nat) (x : ℚ) (count precision : Nat) (hx : 0 ≤ x) :
    0 ≤ upperTail n x count precision :=
  le_min (by norm_num) (mul_nonneg
    ((GeneralExpEnclosure.expBounds x count precision).lower_nonnegative.trans
      (GeneralExpEnclosure.expBounds x count precision).lower_le_upper)
    (polynomial_nonnegative n x hx))

theorem upperTail_le_one (n : Nat) (x : ℚ) (count precision : Nat) : upperTail n x count precision ≤ 1 :=
  min_le_left _ _

theorem upperTail_sound (n : Nat) (x : ℚ) (count precision : Nat) (h0 : 0 ≤ x) (hmax : x ≤ 2^count) :
    (ProbabilityTheory.gammaMeasure ((n : ℝ)+1) 1).real (Ioi (x : ℝ)) ≤
      (upperTail n x count precision : ℝ) := by
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
    (show 0 < (n : ℝ)+1 by positivity) (show (0 : ℝ) < 1 by norm_num)
  have hx : (0 : ℝ) ≤ x := by exact_mod_cast h0
  rw [upperTail,Rat.cast_min,Rat.cast_one,Rat.cast_mul,polynomial_cast]
  apply le_min (measureReal_le_one)
  rw [Stochastic.IntegerGamma.gamma_tail_closed n x hx]
  exact mul_le_mul_of_nonneg_right (GeneralExpEnclosure.expBounds_sound x count precision h0 hmax).2
    (by rw [← polynomial_cast]; exact_mod_cast polynomial_nonnegative n x h0)

end Stochastic.IntegerGammaBounds
