-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.Walsh.Law
public import Stochastic.Randomness.RademacherThree
@[expose] public section

namespace Stochastic.WalshBlock
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem moments (k : Nat) : RademacherThree.Moments (seedProgram k) (realValue (k := k)) where
  unit address seed := by
    change (value address seed : ℝ) * (value address seed : ℝ) = 1
    exact_mod_cast value_square address seed
  mean := mean_zero
  pair := pair_moment
  triple := triple_moment

/-- The common-sign Walsh family has the full three-wise independent
Rademacher law, not merely uncorrelated outputs. -/
theorem limited_independent (k : Nat) :
    LimitedIndependent 3 (realValue (k := k)) (seedProgram k).law.toMeasure :=
  RademacherThree.limited_real _ _ (moments k)

def outputBit {k : Nat} (address : Bits k) (seed : Seed k) : Bool :=
  decide (value address seed = -1)

theorem output_eq {k : Nat} (address : Bits k) (seed : Seed k) :
    RademacherThree.output (realValue (k := k)) address seed = outputBit address seed := by
  rcases mul_self_eq_one_iff.mp (value_square address seed) with positive | negative
  · norm_num [RademacherThree.output, realValue, outputBit, positive]
  · norm_num [RademacherThree.output, realValue, outputBit, negative]

/-- Every selected tuple of at most three distinct outputs is exactly
uniform. Its sampler consumes the same `k+1` bits used by `value`. -/
theorem tuple_law {k t : Nat} (sites : Fin t → Bits k) (distinct : Function.Injective sites)
    (budget : t ≤ 3) :
    (seedProgram k).law.map (fun seed i => outputBit (sites i) seed) =
      (EntropyBits.bitProgram t).law := by
  have functions : (fun seed i => outputBit (sites i) seed) =
      (fun seed i => RademacherThree.output (realValue (k := k)) (sites i) seed) := by
    funext seed i
    exact (output_eq (sites i) seed).symm
  rw [functions]
  exact RademacherThree.tuple_law _ _ (moments k) sites distinct budget

theorem output_card (k : Nat) : Fintype.card (Bits k) = 2^k := by
  simp [Bits]

theorem seed_card (k : Nat) : Fintype.card (Seed k) = 2^(k+1) := by
  simp [Seed, Bits, pow_succ, Nat.mul_comm]

/-- Exact probability of the complete block's rare nonzero Walsh spike. -/
theorem spike_probability (k : Nat) :
    (seedProgram k).expect (fun seed => if seed.2 = (fun _ => false) then (1 : ℝ) else 0) =
      ((2 : ℝ)⁻¹)^k := by
  classical
  have each (bit : Bool) :
      (∑ seed : Bits k, if (bit, seed).2 = (fun _ => false) then (1 : ℝ) else 0) = 1 := by
    simp
  rw [expect_sum, Fintype.sum_prod_type]
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, mul_one]
  rw [pow_succ]
  ring

end Stochastic.WalshBlock
