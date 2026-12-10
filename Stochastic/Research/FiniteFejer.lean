-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Tactic
@[expose] public section

namespace Stochastic.AffineQuadraticFejer
open ZMod AddChar
open scoped BigOperators

variable {p : Nat} [NeZero p]

noncomputable def intervalSum (N : Nat) (x : ZMod p) : ℂ :=
  ∑ j : Fin N, stdAddChar (x * (j.val : ZMod p))

noncomputable def kernel (N : Nat) (x : ZMod p) : ℝ :=
  Complex.normSq (intervalSum N x) / ((N : ℝ) * (p : ℝ))

theorem character_conj (x : ZMod p) :
    starRingEnd ℂ (stdAddChar x) = stdAddChar (-x) := by
  rw [map_neg_eq_inv]
  exact (Complex.inv_eq_conj (by simp only [stdAddChar_apply, Circle.norm_coe])).symm

theorem interval_normSq (N : Nat) (x : ZMod p) :
    (Complex.normSq (intervalSum N x) : ℂ) =
      ∑ j : Fin N, ∑ k : Fin N, stdAddChar (x * ((j.val : ZMod p) - (k.val : ZMod p))) := by
  rw [← Complex.mul_conj]
  unfold intervalSum
  rw [map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, character_conj, ← map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]

omit [NeZero p] in
theorem finite_cast_injective {N : Nat} (bound : N ≤ p) (j k : Fin N) :
    ((j.val : ZMod p) - (k.val : ZMod p) = 0) ↔ j = k := by
  rw [sub_eq_zero]
  constructor
  · intro equal
    apply Fin.ext
    have values := congrArg ZMod.val equal
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (j.isLt.trans_le bound),
      Nat.mod_eq_of_lt (k.isLt.trans_le bound)] using values
  · intro equal
    subst k
    rfl

theorem interval_energy {N : Nat} (bound : N ≤ p) :
    (∑ x : ZMod p, Complex.normSq (intervalSum N x)) = (N : ℝ) * (p : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [interval_normSq]
  have reorder (f : ZMod p → Fin N → Fin N → ℂ) :
      (∑ x : ZMod p, ∑ j : Fin N, ∑ k : Fin N, f x j k) =
        ∑ j : Fin N, ∑ k : Fin N, ∑ x : ZMod p, f x j k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_comm
  rw [reorder]
  have each (j k : Fin N) :
      (∑ x : ZMod p, stdAddChar (x * ((j.val : ZMod p) - (k.val : ZMod p)))) =
        if j = k then (p : ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar p)]
    simp only [finite_cast_injective bound j k, ZMod.card, Nat.cast_ite, Nat.cast_zero]
  simp_rw [each]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem kernel_nonneg (N : Nat) (x : ZMod p) : 0 ≤ kernel N x := by
  exact div_nonneg (Complex.normSq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The finite Fejér kernel is a probability mass function when its interval
does not wrap around the cyclic group. -/
theorem kernel_sum {N : Nat} (positive : 0 < N) (bound : N ≤ p) :
    (∑ x : ZMod p, kernel N x) = 1 := by
  unfold kernel
  rw [← Finset.sum_div, interval_energy bound]
  exact div_self (mul_ne_zero (by exact_mod_cast positive.ne')
    (by exact_mod_cast (NeZero.ne p)))

noncomputable def smooth (N : Nat) (g : ZMod p → ℝ) (x : ZMod p) : ℝ :=
  ∑ y : ZMod p, kernel N y * g (x + y)

theorem smooth_abs_le {N : Nat} (positive : 0 < N) (bound : N ≤ p)
    (g : ZMod p → ℝ) {M : ℝ} (bounded : ∀ x, |g x| ≤ M) (x : ZMod p) :
    |smooth N g x| ≤ M := by
  unfold smooth
  calc
    |∑ y : ZMod p, kernel N y * g (x + y)| ≤
        ∑ y : ZMod p, |kernel N y * g (x + y)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : ZMod p, kernel N y * |g (x + y)| := by
      apply Finset.sum_congr rfl
      intro y _
      rw [abs_mul, abs_of_nonneg (kernel_nonneg N y)]
    _ ≤ ∑ y : ZMod p, kernel N y * M := Finset.sum_le_sum (fun y _ =>
      mul_le_mul_of_nonneg_left (bounded (x + y)) (kernel_nonneg N y))
    _ = M := by rw [← Finset.sum_mul, kernel_sum positive bound, one_mul]

theorem smooth_difference_abs_le {N : Nat} (positive : 0 < N) (bound : N ≤ p)
    (g : ZMod p → ℝ) {M : ℝ} (bounded : ∀ x, |g x| ≤ M) (x y : ZMod p) :
    |smooth N g x - smooth N g y| ≤ 2 * M := by
  calc
    |smooth N g x - smooth N g y| ≤ |smooth N g x| + |smooth N g y| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (smooth N g x) 0 (smooth N g y)
    _ ≤ M + M := add_le_add (smooth_abs_le positive bound g bounded x)
      (smooth_abs_le positive bound g bounded y)
    _ = 2 * M := by ring

end Stochastic.AffineQuadraticFejer
