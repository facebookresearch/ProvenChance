-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.QuadraticPrimePrefix
public import Stochastic.Research.QuadraticHarmonic
public import Stochastic.Research.QuadraticPotentialNorm
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod

/-- Quadratic-character prefix sums exceed every fixed multiple of the square
root of the prime along explicitly constructed arbitrarily large primes. -/
theorem exists_large_character_prefix (A : ℝ) (threshold : Nat) :
    ∃ (p : Nat) (prime : p.Prime), threshold < p ∧ p % 8 = 7 ∧
      (letI : Fact p.Prime := ⟨prime⟩
       ∃ k : Nat, k ≤ p ∧ A * Real.sqrt p <
         |CyclicMax.prefixSum (AffineQuadraticCharacter.path p) k|) := by
  obtain ⟨m, m_positive, harmonic_large⟩ := harmonic_unbounded (8 * Real.pi * A)
  obtain ⟨p, prime, large, _, residue, values⟩ :=
    AffineQuadraticPrimeConstruction.exists_prime_character_prefix (2 * m) (max threshold (6 * m))
  let : Fact p.Prime := ⟨prime⟩
  have threshold_large : threshold < p := (le_max_left threshold (6 * m)).trans_lt large
  have length : 6 * m ≤ p := ((le_max_right threshold (6 * m)).trans_lt large).le
  have p_positive : (0 : ℝ) < p := by exact_mod_cast prime.pos
  have m_real_positive : (0 : ℝ) < m := by exact_mod_cast m_positive
  have N_positive : 0 < 2 * m := by omega
  have three_mod_four : p % 4 = 3 := by omega
  have odd : p ≠ 2 := by omega
  have prefix_values (n : Nat) (positive : 1 ≤ n) (bound : n < 2 * m) :
      quadraticChar (ZMod p) (n : ZMod p) = 1 := values n positive bound.le
  have exact_norm := smoothedPotential_norm p N_positive three_mod_four (by omega) prefix_values
  have harmonic_bound := cotangentSum_harmonic_lower p m_positive length
  have norm_lower : Real.sqrt p * (harmonic m : ℝ) / (4 * Real.pi) ≤
      ‖smoothedPotential p (2 * m)‖ := by
    rw [exact_norm]
    calc
      Real.sqrt p * (harmonic m : ℝ) / (4 * Real.pi) =
          Real.sqrt p * (((m : ℝ) * p / (2 * Real.pi)) * (harmonic m : ℝ)) /
            ((2 * m : Nat) * (p : ℝ)) := by
        push_cast
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left harmonic_bound (Real.sqrt_nonneg _)) (by positivity)
  refine ⟨p, prime, threshold_large, residue, ?_⟩
  by_contra none
  have prefix_bounded (k : Nat) (bound : k ≤ p) :
      |CyclicMax.prefixSum (AffineQuadraticCharacter.path p) k| ≤ A * Real.sqrt p := by
    exact le_of_not_gt (fun greater => none ⟨k, bound, greater⟩)
  have norm_upper := smoothedPotential_upper p N_positive (by omega) odd
    (prefix_bound_for_potential p odd prefix_bounded)
  have norm_greater : 2 * (A * Real.sqrt p) <
      Real.sqrt p * (harmonic m : ℝ) / (4 * Real.pi) := by
    calc
      2 * (A * Real.sqrt p) = Real.sqrt p * (8 * Real.pi * A) / (4 * Real.pi) := by
        field_simp
        ring
      _ < _ := div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left harmonic_large (Real.sqrt_pos.mpr p_positive)) (by positivity)
  linarith

end Stochastic.AffineQuadraticGauss
