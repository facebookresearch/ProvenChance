-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Laplace.CDF
public import Stochastic.Sampling.Exponential.Enclosure
@[expose] public section

namespace Stochastic.LaplaceEnclosure
open ExponentialEnclosure

theorem cdf_nonnegative_branch (x : ℝ) (hx : 0 ≤ x) :
    LaplaceCDF.cdf x = (1+ExponentialCDF.cdf x)/2 := by
  unfold LaplaceCDF.cdf ExponentialCDF.cdf
  rw [ite_eq_right (not_lt.mpr hx)]
  ring

theorem cdf_negative_branch (x : ℝ) (hx : x < 0) :
    LaplaceCDF.cdf x = (1-ExponentialCDF.cdf (-x))/2 := by
  unfold LaplaceCDF.cdf ExponentialCDF.cdf
  rw [ite_eq_left hx,neg_neg]
  ring

theorem upper_tail_128 : 1-LaplaceCDF.cdf 128 ≤ (tailBudget : ℝ) := by
  have h := ExponentialBounds.exp_neg_128_upper
  have ht : (0 : ℝ) ≤ (tailBudget : ℝ) := by unfold tailBudget; positivity
  have he : (tailBudget : ℝ) = 1/2^140 := by
    with_unfolding_all norm_num [tailBudget]
  rw [← he] at h
  unfold LaplaceCDF.cdf
  norm_num only [show ¬ (128 : ℝ) < 0 by norm_num,ite_false]
  linarith

theorem lower_tail_neg_128 : LaplaceCDF.cdf (-128) ≤ (tailBudget : ℝ) := by
  have h := ExponentialBounds.exp_neg_128_upper
  have ht : (0 : ℝ) ≤ (tailBudget : ℝ) := by unfold tailBudget; positivity
  have he : (tailBudget : ℝ) = 1/2^140 := by
    with_unfolding_all norm_num [tailBudget]
  rw [← he] at h
  unfold LaplaceCDF.cdf
  norm_num only [show (-128 : ℝ) < 0 by norm_num,ite_true]
  linarith

def bounds (x : ℚ) : PartialCDFSearch.RawBounds :=
  if |x| ≤ 128 then
    let b := positiveCDFBounds |x|
    if x < 0 then ⟨(1-b.upper)/2,(1-b.lower)/2⟩
    else ⟨(1+b.lower)/2,(1+b.upper)/2⟩
  else if x < 0 then ⟨0,tailBudget⟩ else ⟨1-tailBudget,1⟩

theorem bounds_sound (x : ℚ) :
    ((bounds x).lower : ℝ) ≤ LaplaceCDF.cdf x ∧
      LaplaceCDF.cdf x ≤ ((bounds x).upper : ℝ) := by
  unfold bounds
  split_ifs with habs hx hx
  · have h := positiveCDFBounds_sound |x| (abs_nonneg x)
    rw [abs_of_neg hx] at h
    rw [abs_of_neg hx]
    have hc : (x : ℝ) < 0 := by exact_mod_cast hx
    rw [cdf_negative_branch _ hc]
    simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat]
    rw [Rat.cast_neg] at h
    constructor <;> linarith [h.1,h.2]
  · have h := positiveCDFBounds_sound |x| (abs_nonneg x)
    rw [abs_of_nonneg (le_of_not_gt hx)] at h
    rw [abs_of_nonneg (le_of_not_gt hx)]
    have hc : 0 ≤ (x : ℝ) := by exact_mod_cast le_of_not_gt hx
    rw [cdf_nonnegative_branch _ hc]
    simp only [Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat]
    constructor <;> linarith [h.1,h.2]
  · have ha : (x : ℝ) ≤ -128 := by
      have h := lt_of_not_ge habs
      rw [abs_of_neg hx] at h
      exact_mod_cast (show x ≤ (-128 : ℚ) by linarith)
    have hm := LaplaceCDF.cdf_strictMono.monotone ha
    have ht := lower_tail_neg_128
    simpa only [Rat.cast_zero] using
      And.intro (LaplaceCDF.cdf_positive x).le (hm.trans ht)
  · have ha : (128 : ℝ) ≤ x := by
      have h := lt_of_not_ge habs
      rw [abs_of_nonneg (le_of_not_gt hx)] at h
      exact_mod_cast h.le
    have hm := LaplaceCDF.cdf_strictMono.monotone ha
    have ht := upper_tail_128
    simp only [Rat.cast_sub,Rat.cast_one]
    exact ⟨by linarith, (LaplaceCDF.cdf_lt_one x).le⟩

theorem bounds_central_width (x : ℚ)
    (hlo : tailBudget < (bounds x).upper)
    (hhi : (bounds x).lower < 1-tailBudget) :
    (bounds x).upper-(bounds x).lower ≤ cdfBudget := by
  unfold bounds at hlo hhi ⊢
  split_ifs at hlo hhi ⊢ with habs hx hx
  · have h := positiveCDFBounds_width |x| (abs_nonneg x) habs
    have he : (1-(positiveCDFBounds |x|).lower)/2-
        (1-(positiveCDFBounds |x|).upper)/2 =
        ((positiveCDFBounds |x|).upper-(positiveCDFBounds |x|).lower)/2 := by ring
    rw [he]
    have hp : 0 ≤ cdfBudget := by unfold cdfBudget; positivity
    linarith
  · have h := positiveCDFBounds_width |x| (abs_nonneg x) habs
    have he : (1+(positiveCDFBounds |x|).upper)/2-
        (1+(positiveCDFBounds |x|).lower)/2 =
        ((positiveCDFBounds |x|).upper-(positiveCDFBounds |x|).lower)/2 := by ring
    rw [he]
    have hp : 0 ≤ cdfBudget := by unfold cdfBudget; positivity
    linarith
  · exact False.elim (lt_irrefl _ hlo)
  · exact False.elim (lt_irrefl _ hhi)

end Stochastic.LaplaceEnclosure
