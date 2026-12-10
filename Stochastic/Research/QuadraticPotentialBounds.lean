-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.QuadraticCotangentSum
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod AffineQuadraticFejer
open scoped BigOperators
variable (p : Nat) [Fact p.Prime]

theorem realPotential_origin_bound {M : ℝ}
    (bounded : ∀ x : ZMod p, |realPotential p x - realPotential p 0| ≤ M) :
    |realPotential p 0| ≤ M := by
  have p_positive : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have centered_sum :
      (∑ x : ZMod p, (realPotential p x - realPotential p 0)) =
        -(p : ℝ) * realPotential p 0 := by
    rw [Finset.sum_sub_distrib, realPotential_sum]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have sum_bound :
      |∑ x : ZMod p, (realPotential p x - realPotential p 0)| ≤ (p : ℝ) * M := by
    calc
      _ ≤ ∑ x : ZMod p, |realPotential p x - realPotential p 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : ZMod p, M := Finset.sum_le_sum (fun x _ => bounded x)
      _ = (p : ℝ) * M := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [centered_sum, abs_mul, abs_neg, abs_of_pos p_positive] at sum_bound
  exact (mul_le_mul_iff_right₀ p_positive).mp sum_bound

theorem smoothedPotential_upper {N : Nat} (positive : 0 < N) (bound : N ≤ p)
    (odd : p ≠ 2) {M : ℝ}
    (bounded : ∀ x : ZMod p, |realPotential p x - realPotential p 0| ≤ M) :
    ‖smoothedPotential p N‖ ≤ 2 * M := by
  have origin := realPotential_origin_bound p bounded
  have all_bounded (x : ZMod p) : |realPotential p x| ≤ 2 * M := by
    calc
      |realPotential p x| = |(realPotential p x - realPotential p 0) + realPotential p 0| :=
        by ring_nf
      _ ≤ |realPotential p x - realPotential p 0| + |realPotential p 0| := abs_add_le _ _
      _ ≤ M + M := add_le_add (bounded x) origin
      _ = 2 * M := by ring
  have real_value (x : ZMod p) : potential p x = (realPotential p x : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using realPotential_imaginary p odd x
  have smoothed_real : smoothedPotential p N = (smooth N (realPotential p) 0 : ℂ) := by
    unfold smoothedPotential smooth
    simp only [real_value, zero_add]
    push_cast
    rfl
  rw [smoothed_real, Complex.norm_real]
  exact smooth_abs_le positive bound (realPotential p) all_bounded 0

theorem prefix_bound_for_potential (odd : p ≠ 2) {M : ℝ}
    (bounded : ∀ k : Nat, k ≤ p → |CyclicMax.prefixSum (AffineQuadraticCharacter.path p) k| ≤ M)
    (x : ZMod p) : |realPotential p x - realPotential p 0| ≤ M := by
  have value := realPotential_prefix p odd x.val
  rw [ZMod.natCast_zmod_val] at value
  rw [value]
  exact bounded x.val (ZMod.val_lt x).le

end Stochastic.AffineQuadraticGauss
