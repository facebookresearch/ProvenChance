-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.Walsh.Block
public import Stochastic.Randomness.EntropyBits
public import Stochastic.Expectation
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Algebra.Ring.Commute
@[expose] public section

namespace Stochastic.WalshBlock
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Exactly `k+1` independent fair bits, with no expanded shorter seed. -/
def seedEquiv (k : Nat) : (Fin (k+1) → Bool) ≃ Seed k where
  toFun bits := (bits 0, Fin.tail bits)
  invFun seed := Fin.cons seed.1 seed.2
  left_inv := Fin.cons_self_tail
  right_inv seed := by
    cases seed
    simp only [Fin.cons_zero, Fin.tail_cons]

def seedProgram (k : Nat) : Program (Seed k) :=
  (EntropyBits.bitProgram (k+1)).map (seedEquiv k)

theorem seed_mass (k : Nat) (seed : Seed k) :
    (seedProgram k).law seed = ((2 : ℝ≥0∞)⁻¹)^(k+1) := by
  rw [seedProgram, Program.law_map, PairwiseGenerator.map_equiv_apply, EntropyBits.bit_mass]

theorem measure_mass (k : Nat) (seed : Seed k) :
    (seedProgram k).law.toMeasure.real {seed} = ((2 : ℝ)⁻¹)^(k+1) := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ seed (measurableSet_singleton seed),
    seed_mass, ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

theorem expect_sum {k : Nat} (f : Seed k → ℝ) :
    (seedProgram k).expect f = ((2 : ℝ)⁻¹)^(k+1) * ∑ seed, f seed := by
  rw [Program.expect_eq_integral, integral_fintype (Program.integrable_law _ _)]
  simp_rw [measure_mass, smul_eq_mul]
  rw [← Finset.mul_sum]

noncomputable def realValue {k : Nat} (address : Bits k) (seed : Seed k) : ℝ :=
  value address seed

theorem mean_zero {k : Nat} (address : Bits k) :
    (seedProgram k).expect (realValue address) = 0 := by
  have cancellation : (∑ seed : Seed k, realValue address seed) = 0 := by
    change (∑ seed : Seed k, (value address seed : ℝ)) = 0
    exact_mod_cast sum_value address
  rw [expect_sum, cancellation, mul_zero]

theorem second_moment {k : Nat} (address : Bits k) :
    (seedProgram k).expect (fun seed => realValue address seed ^ 2) = 1 := by
  have constant : (fun seed => realValue address seed ^ 2) = (fun _ : Seed k => (1 : ℝ)) := by
    funext seed
    unfold realValue
    have integer : value address seed ^ 2 = 1 := by
      simpa only [pow_two] using value_square address seed
    exact_mod_cast integer
  rw [constant, Program.expect_const]

theorem pair_moment {k : Nat} (a b : Bits k) (different : a ≠ b) :
    (seedProgram k).expect (fun seed => realValue a seed * realValue b seed) = 0 := by
  have cancellation : (∑ seed : Seed k, realValue a seed * realValue b seed) = 0 := by
    change (∑ seed : Seed k, (value a seed : ℝ) * (value b seed : ℝ)) = 0
    exact_mod_cast sum_pair a b different
  rw [expect_sum, cancellation, mul_zero]

theorem triple_moment {k : Nat} (a b c : Bits k) :
    (seedProgram k).expect
      (fun seed => realValue a seed * realValue b seed * realValue c seed) = 0 := by
  have cancellation :
      (∑ seed : Seed k, realValue a seed * realValue b seed * realValue c seed) = 0 := by
    change (∑ seed : Seed k, (value a seed : ℝ) * (value b seed : ℝ) * (value c seed : ℝ)) = 0
    exact_mod_cast sum_triple a b c
  rw [expect_sum, cancellation, mul_zero]

/-- A sign comparison is the exact Bernoulli indicator, not an approximation. -/
theorem point_indicator {k : Nat} (address : Bits k) (seed : Seed k) (bit : Bool) :
    (if value address seed = sign bit then (1 : ℝ) else 0) =
      (1 + (sign bit : ℝ) * realValue address seed) / 2 := by
  rcases mul_self_eq_one_iff.mp (value_square address seed) with positive | negative
  · cases bit <;> norm_num [realValue, positive, sign]
  · cases bit <;> norm_num [realValue, negative, sign]

end Stochastic.WalshBlock
