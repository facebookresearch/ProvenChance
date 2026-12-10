-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.Bounds
public import Stochastic.Numeric.UnitDyadicBounds
public import Stochastic.Sampling.PartialCDFSearch
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ExponentialEnclosure
open FloatLib.Numerics FloatLib.Numerics.Enclosure UnitDyadicBounds

def reduced (x : ℚ) : ℚ := -x/128

theorem reduced_abs (x : ℚ) (h0 : 0 ≤ x) (h128 : x ≤ 128) : |reduced x| ≤ 1 := by
  unfold reduced
  have h : -x/128 ≤ (0 : ℚ) := by linarith
  rw [abs_of_nonpos h]
  linarith

theorem radius_nonnegative (x : ℚ) (n : Nat) : 0 ≤ expRadius x n := by
  rw [expRadius_def]
  positivity

theorem base_order (x : ℚ) : (expSmall (reduced x) 63).lo ≤ (expSmall (reduced x) 63).hi := by
  rw [expSmall,RationalInterval.around_def]
  dsimp only
  linarith [radius_nonnegative (reduced x) 64]

def base (x : ℚ) : Bounds :=
  clipped (expSmall (reduced x) 63).lo (expSmall (reduced x) 63).hi (base_order x)

theorem base_sound (x : ℚ) (h0 : 0 ≤ x) (h128 : x ≤ 128) :
    (base x).Contains (Real.exp (reduced x : ℝ)) := by
  have h := contains_expSmall (reduced x) 63 (reduced_abs x h0 h128)
  have hnegative : reduced x ≤ 0 := by unfold reduced; linarith
  have hc : (reduced x : ℝ) ≤ 0 := by exact_mod_cast hnegative
  exact clipped_contains _ _ _ _ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr hc) h.1 h.2

theorem base_width (x : ℚ) :
    (base x).upper-(base x).lower ≤ 2*expRadius (reduced x) 64 := by
  have h := clamp_width (expSmall (reduced x) 63).lo
    (expSmall (reduced x) 63).hi (base_order x)
  have he : (expSmall (reduced x) 63).hi-(expSmall (reduced x) 63).lo =
      2*expRadius (reduced x) 64 := by
    rw [expSmall,RationalInterval.around_def]
    dsimp only
    ring
  exact h.trans_eq he

theorem radius_reduced_le (x : ℚ) (h0 : 0 ≤ x) (h128 : x ≤ 128) :
    expRadius (reduced x) 64 ≤ expRadius 1 64 := by
  rw [expRadius_def,expRadius_def]
  have hp : |reduced x|^64 ≤ (1 : ℚ) := by
    simpa only [one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (reduced_abs x h0 h128) 64
  rw [abs_one,one_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)

/-- Seven outward-rounded squarings restore the scale while keeping every
post-squaring endpoint on a 512-bit dyadic grid. -/
def expBounds (x : ℚ) : Bounds := repeatSquare 512 (base x) 7

theorem expBounds_sound (x : ℚ) (h0 : 0 ≤ x) (h128 : x ≤ 128) :
    (expBounds x).Contains (Real.exp (-(x : ℝ))) := by
  have h := repeatSquare_contains 512 (base x) (Real.exp (reduced x : ℝ))
    (base_sound x h0 h128) 7
  have he : Real.exp (reduced x : ℝ)^(2^7) = Real.exp (-(x : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [reduced,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat]
    norm_num
    ring
  rw [he] at h
  exact h

set_option maxRecDepth 4096 in
theorem width_budget :
    (128 : ℚ)*(2*expRadius 1 64)+254/2^512 ≤ 1/10^78 := by
  with_unfolding_all decide

theorem expBounds_width (x : ℚ) (h0 : 0 ≤ x) (h128 : x ≤ 128) :
    (expBounds x).upper-(expBounds x).lower ≤ (1/10^78 : ℚ) := by
  have h := repeatSquare_width 512 (base x) 7
  have hb := base_width x
  have hr := radius_reduced_le x h0 h128
  norm_num only [show (2 : ℚ)^7 = 128 by norm_num] at h
  change (expBounds x).upper-(expBounds x).lower ≤ _ at h
  have hw : (expBounds x).upper-(expBounds x).lower ≤
      (128 : ℚ)*(2*expRadius 1 64)+254/2^512 := by
    linarith only [h,hb,hr]
  exact hw.trans width_budget

def tailBudget : ℚ := 1/2^140
def cdfBudget : ℚ := 1/10^78

def positiveCDFBounds (x : ℚ) : PartialCDFSearch.RawBounds :=
  if x ≤ 0 then ⟨0,0⟩
  else if x ≤ cdfBudget then ⟨0,x⟩
  else if x ≤ 128 then
    let b := expBounds x
    ⟨1-b.upper,1-b.lower⟩
  else ⟨1-tailBudget,1⟩

theorem positiveCDFBounds_sound (x : ℚ) (h0 : 0 ≤ x) :
    ((positiveCDFBounds x).lower : ℝ) ≤ ExponentialCDF.cdf x ∧
      ExponentialCDF.cdf x ≤ ((positiveCDFBounds x).upper : ℝ) := by
  unfold positiveCDFBounds
  split_ifs with hz ht h128
  · have he : x = 0 := le_antisymm hz h0
    subst x
    simp only [ExponentialCDF.cdf_zero,Rat.cast_zero,le_refl,and_self]
  · have hc : 0 ≤ (x : ℝ) := by exact_mod_cast h0
    exact ⟨by simpa only [Rat.cast_zero] using ExponentialCDF.cdf_nonnegative hc,
      ExponentialBounds.cdf_le_input _⟩
  · have h := expBounds_sound x h0 h128
    dsimp only
    simp only [Rat.cast_sub,Rat.cast_one,ExponentialCDF.cdf]
    constructor <;> linarith [h.1,h.2]
  · have hx : (128 : ℝ) ≤ x := by exact_mod_cast (lt_of_not_ge h128).le
    have hm := ExponentialCDF.cdf_strictMono.monotone hx
    have ht := ExponentialBounds.upper_tail_128
    have he : (tailBudget : ℝ) = 1/2^140 := by
      with_unfolding_all norm_num [tailBudget]
    rw [← he] at ht
    simp only [Rat.cast_sub,Rat.cast_one]
    exact ⟨by linarith, (ExponentialCDF.cdf_lt_one x).le⟩

theorem positiveCDFBounds_width (x : ℚ) (h0 : 0 ≤ x) (h128 : x ≤ 128) :
    (positiveCDFBounds x).upper-(positiveCDFBounds x).lower ≤ cdfBudget := by
  unfold positiveCDFBounds
  split_ifs with hz ht
  · change (0 : ℚ)-(0 : ℚ) ≤ cdfBudget
    rw [sub_self]
    unfold cdfBudget
    positivity
  · simpa only [sub_zero] using ht
  · have h := expBounds_width x h0 h128
    change (1-(expBounds x).lower)-(1-(expBounds x).upper) ≤ _
    change (expBounds x).upper-(expBounds x).lower ≤ cdfBudget at h
    linarith only [h]

end Stochastic.ExponentialEnclosure
