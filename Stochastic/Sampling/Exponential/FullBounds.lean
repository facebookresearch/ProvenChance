-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.Support
public import Stochastic.Sampling.Exponential.Enclosure
@[expose] public section

namespace Stochastic.ExponentialFullBounds
open ExponentialEnclosure

def bounds (x : ℚ) : PartialCDFSearch.RawBounds :=
  if x < 0 then ⟨0,0⟩ else positiveCDFBounds x

theorem bounds_sound (x : ℚ) :
    ((bounds x).lower : ℝ) ≤ ExponentialCDF.actual x ∧
      ExponentialCDF.actual x ≤ ((bounds x).upper : ℝ) := by
  unfold bounds
  split_ifs with hx
  · have h : (x : ℝ) ≤ 0 := by exact_mod_cast hx.le
    rw [ExponentialCDF.actual_of_nonpositive x h]
    norm_num
  · have h : 0 ≤ (x : ℝ) := by exact_mod_cast le_of_not_gt hx
    rw [ExponentialCDF.actual_of_nonnegative x h]
    exact positiveCDFBounds_sound x (le_of_not_gt hx)

theorem bounds_central_width (x : ℚ)
    (hlo : tailBudget < (bounds x).upper)
    (hhi : (bounds x).lower < 1-tailBudget) :
    (bounds x).upper-(bounds x).lower ≤ cdfBudget := by
  unfold bounds at hlo hhi ⊢
  split_ifs at hlo hhi ⊢ with hx
  · have ht : 0 ≤ tailBudget := by unfold tailBudget; positivity
    exact False.elim ((not_lt_of_ge ht) hlo)
  · by_cases h128 : x ≤ 128
    · exact positiveCDFBounds_width x (le_of_not_gt hx) h128
    · have hzero : ¬ x ≤ 0 := by linarith
      have hbudget : ¬ x ≤ cdfBudget := by
        have hb : cdfBudget ≤ (128 : ℚ) := by
          unfold cdfBudget
          norm_num
        exact fun h => h128 (h.trans hb)
      simp only [positiveCDFBounds,hzero,hbudget,h128,↓reduceIte] at hhi
      exact False.elim (lt_irrefl _ hhi)

end Stochastic.ExponentialFullBounds
