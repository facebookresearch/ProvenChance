-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gaussian.Precision
public import Stochastic.Sampling.PartialCDFGated
@[expose] public section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
namespace Stochastic.GaussianEnclosure
open MeasureTheory

def tailBudget : ℚ := 1/2^140
def cdfBudget : ℚ := 1/10^78
theorem density_fourteen_budget : (GaussianBounds.densityBounds 14 256).2/14 ≤ 1/2^140 := by
  with_unfolding_all decide

/-- Both Gaussian tails outside [-14,14] are bounded by rigorous enclosures. -/
theorem upper_tail_fourteen : 1-GaussianCDF.cdf 14 ≤ (1/2^140 : ℝ) := by
  apply (GaussianCDF.mills_upper 14 (by norm_num)).trans
  have h := (GaussianBounds.density_bounds 14 256).2
  have hd := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 14)
  have hb : ((GaussianBounds.densityBounds 14 256).2 : ℝ)/14 ≤ (1/2^140 : ℝ) := by
    have hcast := Rat.cast_le (K := ℝ).mpr density_fourteen_budget
    with_unfolding_all
      simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using hcast
  exact hd.trans hb



/-- Computable enclosures on the whole line, including both extreme tails. -/
def allBounds (x : ℚ) : PartialCDFSearch.RawBounds :=
  if hx : |x| ≤ 14 then
    let point := boundedPoint512 x hx
    ⟨point.lower,point.upper⟩
  else if 0 ≤ x then ⟨1-tailBudget,1⟩ else ⟨0,tailBudget⟩

theorem allBounds_sound (x : ℚ) :
    ((allBounds x).lower : ℝ) ≤ GaussianCDF.cdf x ∧
      GaussianCDF.cdf x ≤ ((allBounds x).upper : ℝ) := by
  unfold allBounds
  split_ifs with hx hpos
  · have h := (boundedPoint512 x hx).sound
    rw [boundedPoint512_coordinate x hx] at h
    exact h
  · have h14 : (14 : ℝ) ≤ x := by
      have ha : (14 : ℚ) < |x| := lt_of_not_ge hx
      rw [abs_of_nonneg hpos] at ha
      exact_mod_cast ha.le
    have hm := GaussianCDF.cdf_strictMono.monotone h14
    have ht := upper_tail_fourteen
    have hbudget : ((tailBudget : ℚ) : ℝ) = 1/2^140 := by norm_num [tailBudget]
    rw [← hbudget] at ht
    simp only [Rat.cast_sub,Rat.cast_one]
    exact ⟨by linarith, (GaussianCDF.cdf_lt_one x).le⟩
  · have h14 : (x : ℝ) ≤ -14 := by
      have ha : (14 : ℚ) < |x| := lt_of_not_ge hx
      rw [abs_of_neg (lt_of_not_ge hpos)] at ha
      exact_mod_cast (show x ≤ (-14 : ℚ) by linarith)
    have hm := GaussianCDF.cdf_strictMono.monotone h14
    have ht := upper_tail_fourteen
    rw [GaussianCDF.cdf_neg] at hm
    have hbudget : ((tailBudget : ℚ) : ℝ) = 1/2^140 := by norm_num [tailBudget]
    rw [← hbudget] at ht
    have hh : GaussianCDF.cdf x ≤ (tailBudget : ℝ) := by linarith
    simpa only [Rat.cast_zero] using And.intro (GaussianCDF.cdf_positive x).le hh

theorem allBounds_central_width (x : ℚ)
    (hlo : tailBudget < (allBounds x).upper)
    (hhi : (allBounds x).lower < 1-tailBudget) :
    (allBounds x).upper-(allBounds x).lower ≤ cdfBudget := by
  unfold allBounds at hlo hhi ⊢
  split_ifs at hlo hhi ⊢ with hx hpos
  · exact boundedPoint512_width x hx
  · exact False.elim (lt_irrefl _ hhi)
  · exact False.elim (lt_irrefl _ hlo)

end Stochastic.GaussianEnclosure
