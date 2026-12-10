-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.QuadraticFejerPotential
public import Stochastic.Research.OrientedPairSums
public import Stochastic.Research.QuadraticSpectrumPairs
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod AffineQuadraticFejer
open scoped BigOperators
variable (p : Nat) [Fact p.Prime]

noncomputable def cotangentTerm (N n : Nat) : ℝ :=
  if n = 0 then 0 else (N - n : Nat) *
    (Real.cos (Real.pi * n / p) / Real.sin (Real.pi * n / p))

noncomputable def cotangentSum (N : Nat) : ℝ := ∑ n : Fin N, cotangentTerm p N n.val

/-- The Fejér average of the exact character potential has an exact finite
cotangent expansion. Its zero-frequency contribution is zero. -/
theorem smoothedPotential_cotangent {N : Nat} (positive : 0 < N)
    (three_mod_four : p % 4 = 3) (length : 3 * N ≤ p)
    (values : ∀ n : Nat, 1 ≤ n → n < N → quadraticChar (ZMod p) (n : ZMod p) = 1) :
    smoothedPotential p N = (p : ℂ)⁻¹ / (N : ℂ) *
      (gauss p * Complex.I) * (cotangentSum p N : ℂ) := by
  rw [smoothedPotential_pairs p positive,
    paired_diagonal_sum (spectrum p) (by simp only [spectrum, ite_true])]
  have each (n : Fin N) :
      (N - n.val : Nat) * (spectrum p (n.val : ZMod p) + spectrum p (-(n.val : ZMod p))) =
        (gauss p * Complex.I) * (cotangentTerm p N n.val : ℂ) := by
    by_cases zero : n.val = 0
    · simp only [zero, Nat.cast_zero, neg_zero, spectrum, ite_true, add_zero,
        mul_zero, cotangentTerm, Complex.ofReal_zero]
    · have n_positive : 0 < n.val := Nat.pos_of_ne_zero zero
      rw [spectrum_pair p three_mod_four n_positive (by omega)
        (values n.val n_positive n.isLt), cotangentTerm, ite_eq_right zero]
      push_cast
      ring
  rw [Finset.sum_congr rfl (fun n _ => each n), ← Finset.mul_sum]
  unfold cotangentSum
  push_cast
  ring

theorem cotangentTerm_nonnegative {N n : Nat} (length : 3 * N ≤ p) (small : n < N) :
    0 ≤ cotangentTerm p N n := by
  by_cases zero : n = 0
  · simp only [cotangentTerm, zero, ite_true, le_refl]
  · have p_positive : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have n_positive : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero zero
    have angle_positive : 0 < Real.pi * n / p := by positivity
    have angle_small : Real.pi * n / p ≤ Real.pi / 3 := by
      apply (div_le_iff₀ p_positive).mpr
      have cast_small : (3 : ℝ) * n ≤ p := by exact_mod_cast (show 3 * n ≤ p by omega)
      nlinarith [Real.pi_pos]
    have lower := AffineQuadraticTrigonometric.cotangent_lower angle_positive angle_small
    rw [cotangentTerm, ite_eq_right zero]
    exact mul_nonneg (Nat.cast_nonneg _) ((by positivity :
      (0 : ℝ) ≤ 1 / (2 * (Real.pi * n / p))).trans lower)

theorem cotangentSum_nonnegative {N : Nat} (length : 3 * N ≤ p) :
    0 ≤ cotangentSum p N := Finset.sum_nonneg (fun n _ =>
      cotangentTerm_nonnegative p length n.isLt)

end Stochastic.AffineQuadraticGauss
