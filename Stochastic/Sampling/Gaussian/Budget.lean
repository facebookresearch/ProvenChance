-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gaussian.Quantile
@[expose] public section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
namespace Stochastic.GaussianQuantile
open MeasureTheory
open scoped ENNReal

theorem cells_le_two_pow64 : cells ≤ 2^64 := by with_unfolding_all decide

theorem tailBudget_nonnegative : (0 : ℚ) ≤ GaussianEnclosure.tailBudget := by
  change (0 : ℚ) ≤ 1 / (2 : ℚ)^140
  positivity

theorem cdfBudget_nonnegative : (0 : ℚ) ≤ GaussianEnclosure.cdfBudget := by
  change (0 : ℚ) ≤ 1 / (10 : ℚ)^78
  positivity

theorem rational_budget :
    (2 : ℚ)*(GaussianEnclosure.tailBudget+1/2^256)+
      2^64*(GaussianEnclosure.cdfBudget+2/2^256) ≤ 1/2^128 := by
  with_unfolding_all decide

theorem real_budget :
    (2 : ℝ)*((GaussianEnclosure.tailBudget : ℝ)+(2^256 : ℝ)⁻¹)+
      2^64*((GaussianEnclosure.cdfBudget : ℝ)+2*(2^256 : ℝ)⁻¹) ≤ 1/2^128 := by
  have h := Rat.cast_le (K := ℝ).mpr rational_budget
  push_cast at h
  with_unfolding_all simpa only [one_div,div_eq_mul_inv,one_mul] using h

theorem failure_two_pow128 : program.law.toMeasure {none} ≤ ENNReal.ofReal (1/2^128) := by
  have ht : (0 : ℝ) ≤ (GaussianEnclosure.tailBudget : ℝ) :=
    Rat.cast_nonneg.mpr tailBudget_nonnegative
  have he : (0 : ℝ) ≤ (GaussianEnclosure.cdfBudget : ℝ) :=
    Rat.cast_nonneg.mpr cdfBudget_nonnegative
  have ha : 0 ≤ (GaussianEnclosure.tailBudget : ℝ)+(2^256 : ℝ)⁻¹ := by positivity
  have hb : 0 ≤ (GaussianEnclosure.cdfBudget : ℝ)+2*(2^256 : ℝ)⁻¹ := by positivity
  have hc : (cells : ℝ≥0∞) ≤ (2^64 : ℝ≥0∞) := by
    exact_mod_cast cells_le_two_pow64
  calc
    program.law.toMeasure {none} ≤ _ := failure_bound
    _ ≤ 2*ENNReal.ofReal ((GaussianEnclosure.tailBudget : ℝ)+(2^256 : ℝ)⁻¹)+
        (2^64 : ℝ≥0∞)*ENNReal.ofReal ((GaussianEnclosure.cdfBudget : ℝ)+2*(2^256 : ℝ)⁻¹) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hc zero_le)
    _ = ENNReal.ofReal ((2 : ℝ)*((GaussianEnclosure.tailBudget : ℝ)+(2^256 : ℝ)⁻¹)+
        2^64*((GaussianEnclosure.cdfBudget : ℝ)+2*(2^256 : ℝ)⁻¹)) := by
      symm
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2^64)]
      norm_num
    _ ≤ ENNReal.ofReal (1/2^128) := ENNReal.ofReal_le_ofReal real_budget

end Stochastic.GaussianQuantile
