-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Score.Log
@[expose] public section

namespace Stochastic.WatermarkLogScore
open FloatLib.Numerics FloatLib.Numerics.Enclosure FloatLib.Numerics.RationalInterval

theorem logSeries_width (x : ℚ) (degree : Nat) :
    (logSeries x degree).hi-(logSeries x degree).lo =
      4*logOneSubRadius ((x-1)/(x+1)) degree := by
  simp only [logSeries_def,RationalInterval.sub,RationalInterval.add_def,RationalInterval.neg,
    logOneSub,RationalInterval.around_def]
  simp only [logOneSubRadius_def,abs_neg]
  ring

theorem radius_bound (t : ℚ) (ht : |t| ≤ 1/3) : logOneSubRadius t 63 ≤ (3/2)/3^64 := by
  rw [logOneSubRadius_def]
  have hp : |t|^64 ≤ (1/3 : ℚ)^64 := pow_le_pow_left₀ (abs_nonneg _) ht 64
  have hden : 0 < 1-|t| := by linarith
  apply (div_le_iff₀ hden).mpr
  have hb : (1/3 : ℚ)^64 = 1/3^64 := by rw [div_pow,one_pow]
  have he : ((3/2)/3^64 : ℚ)*(2/3) = 1/3^64 := by ring
  rw [hb] at hp
  have hm := mul_le_mul_of_nonneg_left (show (2/3 : ℚ) ≤ 1-|t| by linarith)
    (show (0 : ℚ) ≤ (3/2)/3^64 by positivity)
  rw [he] at hm
  exact hp.trans hm

theorem series_width_bound (x : ℚ) (hx0 : 1 ≤ x) (hx2 : x ≤ 2) :
    (logSeries x 63).hi-(logSeries x 63).lo ≤ (6 : ℚ)/3^64 := by
  have ht : |(x-1)/(x+1)| ≤ (1/3 : ℚ) := by
    have hden : 0 < x+1 := by linarith
    rw [abs_of_nonneg (div_nonneg (by linarith) hden.le)]
    apply (div_le_iff₀ hden).mpr
    linarith
  rw [logSeries_width]
  have h := mul_le_mul_of_nonneg_left (radius_bound _ ht) (by norm_num : (0 : ℚ) ≤ 4)
  have he : (4 : ℚ)*((3/2)/3^64) = 6/3^64 := by ring
  exact h.trans_eq he

theorem inverseTicket_bounded (word : Word) : inverseTicket word ≤ (2^32 : ℚ) := by
  have hw : (word.val : ℚ)+1 ≤ 2^32 := by exact_mod_cast Nat.succ_le_of_lt word.isLt
  unfold inverseTicket
  rw [inv_eq_one_div]
  apply (div_le_iff₀ (sub_pos.mpr (uniform_lt_one word))).mpr
  unfold uniform
  have he : (2^32 : ℚ)*(1-(word.val : ℚ)/2^32) = 2^32-word.val := by field_simp
  rw [he]
  linarith

theorem scale_bounded (word : Word) : scale word ≤ 32 := by
  have hp : (2 : ℚ)^(scale word) ≤ inverseTicket word :=
    (one_le_div (show (0 : ℚ) < 2^(scale word) by positivity)).mp (reduced_bounds word).1
  by_contra h
  have hk : 33 ≤ scale word := by omega
  have hm : (2 : ℚ)^33 ≤ 2^(scale word) := pow_le_pow_right₀ (by norm_num) hk
  have he := hm.trans (hp.trans (inverseTicket_bounded word))
  norm_num at he

def errorBound : ℚ := 198/3^64

theorem interval_width (word : Word) : (interval word).hi-(interval word).lo ≤ errorBound := by
  have hr := series_width_bound (reduced word) (reduced_bounds word).1 (reduced_bounds word).2.le
  have ht := series_width_bound 2 (by norm_num) (le_refl _)
  have hs : (scale word : ℚ) ≤ 32 := by exact_mod_cast scale_bounded word
  have hsc : (0 : ℚ) ≤ scale word := Nat.cast_nonneg _
  unfold interval logTwo
  rw [RationalInterval.add_def,RationalInterval.scaleNonnegative_def]
  dsimp only
  have hm := mul_le_mul_of_nonneg_left ht hsc
  have hupper := mul_le_mul_of_nonneg_right hs (show (0 : ℚ) ≤ 6/3^64 by positivity)
  unfold errorBound
  nlinarith

theorem lower_error (word : Word) :
    0 ≤ ExponentialCDF.quantile (uniform word)-(lower word : ℝ) ∧
      ExponentialCDF.quantile (uniform word)-(lower word : ℝ) ≤ (errorBound : ℝ) := by
  have hl := (interval_sound word).1
  have hu := (interval_sound word).2
  have hw : ((interval word).hi : ℝ)-((interval word).lo : ℝ) ≤ (errorBound : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr (interval_width word)
    simpa only [Rat.cast_sub] using h
  have hm : ((interval word).lo : ℝ) ≤ (lower word : ℝ) := by
    rw [lower,Rat.cast_max,Rat.cast_zero]
    exact le_max_right _ _
  exact ⟨sub_nonneg.mpr (lower_sound word),by linarith⟩

end Stochastic.WatermarkLogScore
