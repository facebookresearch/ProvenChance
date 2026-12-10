-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.QuadraticCotangentSum
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.PSeries
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod
open scoped BigOperators
variable (p : Nat) [Fact p.Prime]

theorem cotangent_reciprocal_lower {n : Nat} (positive : 0 < n) (small : 3 * n ≤ p) :
    (p : ℝ) / (2 * Real.pi * n) ≤
      Real.cos (Real.pi * n / p) / Real.sin (Real.pi * n / p) := by
  have p_positive : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have n_positive : (0 : ℝ) < n := by exact_mod_cast positive
  have angle_positive : 0 < Real.pi * n / p := by positivity
  have angle_small : Real.pi * n / p ≤ Real.pi / 3 := by
    apply (div_le_iff₀ p_positive).mpr
    have cast_small : (3 : ℝ) * n ≤ p := by exact_mod_cast small
    nlinarith [Real.pi_pos]
  calc
    (p : ℝ) / (2 * Real.pi * n) = 1 / (2 * (Real.pi * n / p)) := by
      field_simp
    _ ≤ _ := AffineQuadraticTrigonometric.cotangent_lower angle_positive angle_small

theorem cotangentTerm_harmonic_lower {m n : Nat} (length : 6 * m ≤ p)
    (positive : 1 ≤ n) (bound : n ≤ m) :
    ((m : ℝ) * p / (2 * Real.pi)) * (n : ℝ)⁻¹ ≤ cotangentTerm p (2 * m) n := by
  have n_nonzero : n ≠ 0 := by omega
  have cotangent := cotangent_reciprocal_lower p (by omega : 0 < n) (by omega)
  have cotangent_nonnegative : 0 ≤
      Real.cos (Real.pi * n / p) / Real.sin (Real.pi * n / p) :=
    (by positivity : (0 : ℝ) ≤ p / (2 * Real.pi * n)).trans cotangent
  have weight : (m : ℝ) ≤ (2 * m - n : Nat) := by
    exact_mod_cast (show m ≤ 2 * m - n by omega)
  rw [cotangentTerm, ite_eq_right n_nonzero]
  calc
    ((m : ℝ) * p / (2 * Real.pi)) * (n : ℝ)⁻¹ =
        (m : ℝ) * ((p : ℝ) / (2 * Real.pi * n)) := by ring
    _ ≤ (m : ℝ) *
        (Real.cos (Real.pi * n / p) / Real.sin (Real.pi * n / p)) :=
      mul_le_mul_of_nonneg_left cotangent (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right weight cotangent_nonnegative

/-- The finite Fejér cotangent sum dominates a growing harmonic number. -/
theorem cotangentSum_harmonic_lower {m : Nat} (positive : 0 < m) (length : 6 * m ≤ p) :
    ((m : ℝ) * p / (2 * Real.pi)) * (harmonic m : ℝ) ≤ cotangentSum p (2 * m) := by
  have harmonic_sum : (harmonic m : ℝ) = ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  have subset : Finset.Icc 1 m ⊆ Finset.range (2 * m) := by
    intro n member
    simp only [Finset.mem_Icc] at member
    exact Finset.mem_range.mpr (by omega)
  rw [harmonic_sum, Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 m, cotangentTerm p (2 * m) n :=
      Finset.sum_le_sum (fun n member => cotangentTerm_harmonic_lower p length
        (Finset.mem_Icc.mp member).1 (Finset.mem_Icc.mp member).2)
    _ ≤ ∑ n ∈ Finset.range (2 * m), cotangentTerm p (2 * m) n := by
      exact Finset.sum_le_sum_of_subset_of_nonneg subset (fun n member _ =>
        cotangentTerm_nonnegative p (by omega) (Finset.mem_range.mp member))
    _ = cotangentSum p (2 * m) := by
      unfold cotangentSum
      exact (Fin.sum_univ_eq_sum_range (fun n => cotangentTerm p (2 * m) n) (2 * m)).symm

omit [Fact p.Prime] in
theorem harmonic_unbounded (C : ℝ) : ∃ m : Nat, 0 < m ∧ C < (harmonic m : ℝ) := by
  have grows : Filter.Tendsto (fun n : Nat => (harmonic n : ℝ)) Filter.atTop Filter.atTop := by
    convert Real.tendsto_sum_range_one_div_nat_succ_atTop using 1
    ext n
    unfold harmonic
    push_cast
    simp only [one_div]
  obtain ⟨m, large, positive⟩ := ((grows.eventually_gt_atTop C).and
    (Filter.eventually_gt_atTop (0 : Nat))).exists
  exact ⟨m, positive, large⟩

end Stochastic.AffineQuadraticGauss
