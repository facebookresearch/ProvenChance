-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Stochastic.LogRelativeTransport

/-- Relative perturbations of a positive argument produce a controlled
absolute logarithm error. This covers rounding very near the unit endpoint
without an inverse-small-grid amplification of the error. -/
theorem bound (actual ideal error : ℝ) (positive : 0 < ideal) (small : 0≤error)
    (half : error≤(1 : ℝ)/2) (relative : |actual-ideal|≤error*ideal) :
    |Real.log actual-Real.log ideal|≤2*error := by
  have actual_lower : ideal/2≤actual := by
    have h := (abs_le.mp relative).1
    have scale := mul_le_mul_of_nonneg_right half positive.le
    linarith
  have actual_positive : 0<actual := lt_of_lt_of_le (by positivity) actual_lower
  have first := Real.log_le_sub_one_of_pos (div_pos actual_positive positive)
  have second := Real.log_le_sub_one_of_pos (div_pos positive actual_positive)
  rw [Real.log_div actual_positive.ne' positive.ne'] at first
  rw [Real.log_div positive.ne' actual_positive.ne'] at second
  have upper : actual/ideal-1≤error := by
    have h := (abs_le.mp relative).2
    exact (sub_le_iff_le_add.mpr ((div_le_iff₀ positive).mpr (by linarith)))
  have lower : ideal/actual-1≤2*error := by
    have h := (abs_le.mp relative).1
    have scale : error*ideal≤2*error*actual := by
      nlinarith
    exact (sub_le_iff_le_add.mpr ((div_le_iff₀ actual_positive).mpr (by nlinarith)))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Stochastic.LogRelativeTransport
