-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Score.Bisection
@[expose] public section

namespace Stochastic.WatermarkScorePrecision
open FloatLib.Numerics.Enclosure

/-- A small exact rational Taylor check gives a uniform inverse-CDF slope. -/
theorem exp_neg_one_lower : (1/4 : ℝ) ≤ Real.exp (-1) := by
  have h := contains_expSmall (-1) 15 (by norm_num)
  have hl : (1/4 : ℚ) ≤ (expSmall (-1) 15).lo := by with_unfolding_all decide
  have hc := Rat.cast_le (K := ℝ).mpr hl
  have he : (1/4 : ℝ) ≤ ((expSmall (-1) 15).lo : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hc
  simpa only [Rat.cast_neg,Rat.cast_one] using he.trans h.1

theorem exp_neg_32_lower : (1/2^64 : ℝ) ≤ Real.exp (-32) := by
  have he : Real.exp (-32) = Real.exp (-1)^32 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) exp_neg_one_lower 32
  have hq : (1/4 : ℝ)^32 = 1/2^64 := by norm_num
  rw [hq] at h
  exact h

theorem exp_neg_32_upper : Real.exp (-32) ≤ (1/2^32 : ℝ) := by
  have he : Real.exp (-32) = Real.exp (-1)^32 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  have h := pow_le_pow_left₀ (Real.exp_pos _).le
    (ExponentialBounds.exp_neg_one_upper.trans (by norm_num : (3/8 : ℝ) ≤ 1/2)) 32
  norm_num only [one_div,inv_pow] at h ⊢
  exact h

theorem cdf_slope (x y : ℝ) (hxy : x ≤ y) (hy : y ≤ 32) :
    (y-x)/2^64 ≤ ExponentialCDF.cdf y-ExponentialCDF.cdf x := by
  have he : Real.exp (-x) = Real.exp (-y)*Real.exp (y-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hlow : (1/2^64 : ℝ) ≤ Real.exp (-y) :=
    exp_neg_32_lower.trans (Real.exp_le_exp.mpr (by linarith))
  have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos (-y)).le
  have hs := mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr hxy)
  unfold ExponentialCDF.cdf
  rw [he]
  nlinarith

theorem uniform_le_cdf_32 (word : WatermarkScore.Word) :
    (WatermarkScore.uniform word : ℝ) ≤ ExponentialCDF.cdf 32 := by
  have hw : (word.val : ℝ)+1 ≤ 2^32 := by
    exact_mod_cast Nat.succ_le_of_lt word.isLt
  have hp : (0 : ℝ) < 2^32 := by positivity
  have hu : (word.val : ℝ)/2^32 ≤ 1-1/2^32 := by
    apply (div_le_iff₀ hp).mpr
    field_simp
    linarith
  have he := exp_neg_32_upper
  simp only [WatermarkScore.uniform,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,
    ExponentialCDF.cdf]
  linarith

theorem quantile_le_32 (word : WatermarkScore.Word) :
    ExponentialCDF.quantile (WatermarkScore.uniform word) ≤ 32 := by
  apply ExponentialCDF.cdf_strictMono.le_iff_le.mp
  rw [ExponentialCDF.cdf_quantile _ (by exact_mod_cast WatermarkScore.uniform_lt_one word)]
  exact uniform_le_cdf_32 word

theorem lowerLoop_interval (target : ℚ) (fuel : Nat) (lower upper : ℚ)
    (hlu : lower ≤ upper) :
    lower ≤ WatermarkScore.lowerLoop target fuel lower upper ∧
      WatermarkScore.lowerLoop target fuel lower upper ≤ upper := by
  induction fuel generalizing lower upper with
  | zero => exact ⟨le_refl _,hlu⟩
  | succ fuel ih =>
      rw [WatermarkScore.lowerLoop]
      split_ifs
      · have h := ih ((lower+upper)/2) upper (by linarith)
        exact ⟨(by linarith : lower ≤ (lower+upper)/2).trans h.1,h.2⟩
      · have h := ih lower ((lower+upper)/2) (by linarith)
        exact ⟨h.1,h.2.trans (by linarith)⟩

/-- Bisection retains an upper endpoint within its exact dyadic width. A failed
CDF comparison contributes only the proved rational enclosure width. -/
theorem lowerLoop_precision (target : ℚ) (fuel : Nat) (lower upper : ℚ)
    (hl : 0 ≤ lower) (hlu : lower ≤ upper) (hu : upper ≤ 32)
    (hc : (target : ℝ) ≤ ExponentialCDF.cdf upper+(ExponentialEnclosure.cdfBudget : ℝ)) :
    ∃ endpoint : ℚ,
      WatermarkScore.lowerLoop target fuel lower upper ≤ endpoint ∧ endpoint ≤ 32 ∧
      endpoint-WatermarkScore.lowerLoop target fuel lower upper ≤ (upper-lower)/2^fuel ∧
      (target : ℝ) ≤ ExponentialCDF.cdf endpoint+(ExponentialEnclosure.cdfBudget : ℝ) := by
  induction fuel generalizing lower upper with
  | zero => exact ⟨upper,hlu,hu,by simp only [WatermarkScore.lowerLoop,pow_zero,div_one,le_refl],hc⟩
  | succ fuel ih =>
      rw [WatermarkScore.lowerLoop]
      split_ifs with h
      · obtain ⟨endpoint,he,hm,hw,hc⟩ := ih ((lower+upper)/2) upper
          (by linarith) (by linarith) hu hc
        refine ⟨endpoint,he,hm,hw.trans ?_,hc⟩
        apply le_of_eq
        have hp : (2 : ℚ)^fuel ≠ 0 := by positivity
        rw [pow_succ]
        field_simp; ring
      · have hmid : 0 ≤ (lower+upper)/2 := by linarith
        have hs := (ExponentialEnclosure.positiveCDFBounds_sound ((lower+upper)/2) hmid).1
        have hw := ExponentialEnclosure.positiveCDFBounds_width ((lower+upper)/2) hmid (by linarith)
        have ht : (target : ℝ) < ((ExponentialEnclosure.positiveCDFBounds ((lower+upper)/2)).upper : ℝ) := by
          exact_mod_cast lt_of_not_ge h
        have hwr : ((ExponentialEnclosure.positiveCDFBounds ((lower+upper)/2)).upper : ℝ)-
            ((ExponentialEnclosure.positiveCDFBounds ((lower+upper)/2)).lower : ℝ) ≤
              (ExponentialEnclosure.cdfBudget : ℝ) := by exact_mod_cast hw
        have hc' : (target : ℝ) ≤ ExponentialCDF.cdf (((lower+upper)/2 : ℚ) : ℝ)+(ExponentialEnclosure.cdfBudget : ℝ) := by
          linarith
        obtain ⟨endpoint,he,hm,hw,hc⟩ := ih lower ((lower+upper)/2)
          hl (by linarith) (by linarith) hc'
        refine ⟨endpoint,he,hm,hw.trans ?_,hc⟩
        apply le_of_eq
        have hp : (2 : ℚ)^fuel ≠ 0 := by positivity
        rw [pow_succ]
        field_simp; ring

def errorBound : ℚ := 32/2^64+2^64/10^78

theorem errorBound_correct (word : WatermarkScore.Word) :
    0 ≤ ExponentialCDF.quantile (WatermarkScore.uniform word)-(WatermarkScore.lower word : ℝ) ∧
    ExponentialCDF.quantile (WatermarkScore.uniform word)-(WatermarkScore.lower word : ℝ) ≤ (errorBound : ℝ) := by
  have hbudget : (0 : ℝ) ≤ (ExponentialEnclosure.cdfBudget : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ ExponentialEnclosure.cdfBudget by unfold ExponentialEnclosure.cdfBudget; positivity)
  have hstart : (WatermarkScore.uniform word : ℝ) ≤ ExponentialCDF.cdf ((32 : ℚ) : ℝ)+(ExponentialEnclosure.cdfBudget : ℝ) := by
    have h := (uniform_le_cdf_32 word).trans (le_add_of_nonneg_right hbudget)
    simpa only [Rat.cast_ofNat] using h
  obtain ⟨endpoint,he,_hm,hw,hc⟩ := lowerLoop_precision (WatermarkScore.uniform word) 64 0 32
    (by norm_num) (by norm_num) (le_refl _) hstart
  have hwr : (endpoint : ℝ)-(WatermarkScore.lower word : ℝ) ≤ (32 : ℝ)/2^64 := by
    have hq : endpoint-WatermarkScore.lower word ≤ (32 : ℚ)/2^64 := by
      simpa only [WatermarkScore.lower,sub_zero] using hw
    have hr := Rat.cast_le (K := ℝ).mpr hq
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] using hr
  have hb : (ExponentialEnclosure.cdfBudget : ℝ) = 1/10^78 := by
    norm_num [ExponentialEnclosure.cdfBudget]
  have herr : (errorBound : ℝ) = 32/2^64+2^64/10^78 := by
    norm_num [errorBound]
  refine ⟨sub_nonneg.mpr (WatermarkScore.lower_sound word).2.2,?_⟩
  rw [herr]
  by_cases hq : ExponentialCDF.quantile (WatermarkScore.uniform word) ≤ (endpoint : ℝ)
  · have heps : (0 : ℝ) ≤ 2^64/10^78 := by positivity
    linarith
  · have hs := cdf_slope (endpoint : ℝ) (ExponentialCDF.quantile (WatermarkScore.uniform word))
      (lt_of_not_ge hq).le (quantile_le_32 word)
    rw [ExponentialCDF.cdf_quantile _ (by exact_mod_cast WatermarkScore.uniform_lt_one word)] at hs
    have hgap : (ExponentialCDF.quantile (WatermarkScore.uniform word)-(endpoint : ℝ))/2^64 ≤
        (ExponentialEnclosure.cdfBudget : ℝ) := by linarith
    have hsmall := (div_le_iff₀ (show (0 : ℝ) < 2^64 by positivity)).mp hgap
    rw [hb] at hsmall
    linarith

end Stochastic.WatermarkScorePrecision
