-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.QuadraticFourierPotential
public import Stochastic.Research.CotangentBounds
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod AddChar
variable (p : Nat) [Fact p.Prime]

theorem character_negative (three_mod_four : p % 4 = 3) (t : ZMod p) :
    character p (-t) = -character p t := by
  have odd : p ≠ 2 := by omega
  rw [← neg_one_mul t, map_mul, character_apply,
    quadraticChar_neg_one (by simpa only [ringChar_zmod_n] using odd),
    ZMod.card, χ₄_nat_three_mod_four three_mod_four]
  norm_num

theorem standard_character_natural (n : Nat) :
    stdAddChar (n : ZMod p) =
      Complex.exp (((2 * (Real.pi * n / p) : ℝ) : ℂ) * Complex.I) := by
  rw [← Int.cast_natCast n]
  rw [stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem standard_character_negative_natural (n : Nat) :
    stdAddChar (-(n : ZMod p)) =
      Complex.exp (((-(2 * (Real.pi * n / p)) : ℝ) : ℂ) * Complex.I) := by
  rw [map_neg_eq_inv, standard_character_natural, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- A positive and a negative quadratic-character frequency combine into
one exact cotangent term, including its complex sign. -/
theorem spectrum_pair {n : Nat} (three_mod_four : p % 4 = 3)
    (positive : 0 < n) (small : 3 * n ≤ p)
    (value : quadraticChar (ZMod p) (n : ZMod p) = 1) :
    spectrum p (n : ZMod p) + spectrum p (-(n : ZMod p)) =
      gauss p * Complex.I *
        ((Real.cos (Real.pi * n / p) / Real.sin (Real.pi * n / p) : ℝ) : ℂ) := by
  have p_positive : 0 < p := (Fact.out : p.Prime).pos
  have n_bound : n < p := by omega
  have nonzero : (n : ZMod p) ≠ 0 := by
    intro zero
    have values := congrArg ZMod.val zero
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt n_bound, ZMod.val_zero] at values
    omega
  have real_p_positive : (0 : ℝ) < p := by exact_mod_cast p_positive
  have real_n_positive : (0 : ℝ) < n := by exact_mod_cast positive
  have angle_positive : 0 < Real.pi * n / p := by positivity
  have angle_small : Real.pi * n / p ≤ Real.pi / 3 := by
    apply (div_le_iff₀ real_p_positive).mpr
    have cast_small : (3 : ℝ) * n ≤ p := by exact_mod_cast small
    nlinarith [Real.pi_pos]
  have character_value : character p (n : ZMod p) = 1 := by
    rw [character_apply, value]
    norm_num
  have negative_value : character p (-(n : ZMod p)) = -1 := by
    rw [character_negative p three_mod_four, character_value]
  have plus : spectrum p (n : ZMod p) =
      -gauss p / (stdAddChar (n : ZMod p) - 1) := by
    rw [spectrum, ite_eq_right nonzero, negative_value, neg_one_mul]
  have minus : spectrum p (-(n : ZMod p)) =
      gauss p / (stdAddChar (-(n : ZMod p)) - 1) := by
    rw [spectrum, ite_eq_right (neg_ne_zero.mpr nonzero), neg_neg, character_value, one_mul]
  rw [plus, minus]
  have denominator (t : ZMod p) : stdAddChar t - 1 = -(1 - stdAddChar t) := by ring
  rw [denominator, denominator]
  simp only [div_neg, neg_div, neg_neg]
  calc
    gauss p / (1 - stdAddChar (n : ZMod p)) -
        gauss p / (1 - stdAddChar (-(n : ZMod p))) =
      gauss p * (1 / (1 - stdAddChar (n : ZMod p)) -
        1 / (1 - stdAddChar (-(n : ZMod p)))) := by ring
    _ = _ := by
      rw [standard_character_natural, standard_character_negative_natural,
        AffineQuadraticTrigonometric.paired_exponentials angle_positive angle_small]
      ring

end Stochastic.AffineQuadraticGauss
