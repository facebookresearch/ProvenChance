-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.Enclosure
@[expose] public section

namespace Stochastic.GeneralExpEnclosure
open FloatLib.Numerics FloatLib.Numerics.Enclosure Stochastic.UnitDyadicBounds

/-- Arbitrary binary reduction and dyadic endpoint precision. The native
caller selects precision from the actual argument before evaluating bounds. -/
def reduced (x : ℚ) (count : Nat) : ℚ := -x/2^count

theorem reduced_abs (x : ℚ) (count : Nat) (h0 : 0 ≤ x) (hmax : x ≤ 2^count) :
    |reduced x count| ≤ 1 := by
  have hp : (0 : ℚ) < 2^count := by positivity
  have hn : reduced x count ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) hp.le
  rw [abs_of_nonpos hn,reduced,neg_div,neg_neg]
  exact (div_le_one hp).mpr hmax

theorem base_order (x : ℚ) (count : Nat) :
    (expSmall (reduced x count) 63).lo ≤ (expSmall (reduced x count) 63).hi := by
  rw [expSmall,RationalInterval.around_def]
  dsimp only
  linarith [Stochastic.ExponentialEnclosure.radius_nonnegative (reduced x count) 64]

def base (x : ℚ) (count : Nat) : Bounds :=
  clipped (expSmall (reduced x count) 63).lo (expSmall (reduced x count) 63).hi (base_order x count)

theorem base_sound (x : ℚ) (count : Nat) (h0 : 0 ≤ x) (hmax : x ≤ 2^count) :
    (base x count).Contains (Real.exp (reduced x count : ℝ)) := by
  have h := contains_expSmall (reduced x count) 63 (reduced_abs x count h0 hmax)
  have hn : (reduced x count : ℝ) ≤ 0 := by
    exact_mod_cast (show reduced x count ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) (by positivity))
  exact clipped_contains _ _ _ _ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr hn) h.1 h.2

def expBounds (x : ℚ) (count precision : Nat) : Bounds :=
  repeatSquare precision (base x count) count

theorem expBounds_sound (x : ℚ) (count precision : Nat) (h0 : 0 ≤ x) (hmax : x ≤ 2^count) :
    (expBounds x count precision).Contains (Real.exp (-(x : ℝ))) := by
  have h := repeatSquare_contains precision (base x count) (Real.exp (reduced x count : ℝ))
    (base_sound x count h0 hmax) count
  have he : Real.exp (reduced x count : ℝ)^(2^count) = Real.exp (-(x : ℝ)) := by
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [reduced,Rat.cast_div,Rat.cast_neg,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  rw [he] at h
  exact h

end Stochastic.GeneralExpEnclosure
