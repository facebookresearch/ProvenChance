-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.CDF
@[expose] public section

namespace Stochastic.ExponentialCDF
open MeasureTheory ProbabilityTheory Set

/-- The actual CDF, including its zero plateau on the negative half-line. -/
noncomputable def actual (x : ℝ) : ℝ := max 0 (cdf x)

theorem actual_nonnegative (x : ℝ) : 0 ≤ actual x := le_max_left _ _

theorem actual_of_nonnegative (x : ℝ) (hx : 0 ≤ x) : actual x = cdf x :=
  max_eq_right (cdf_nonnegative hx)

theorem actual_of_nonpositive (x : ℝ) (hx : x ≤ 0) : actual x = 0 := by
  have h : cdf x ≤ 0 := by
    simpa only [cdf_zero] using cdf_strictMono.monotone hx
  exact max_eq_left h

theorem actual_positive_iff (x : ℝ) : 0 < actual x ↔ 0 < x := by
  constructor
  · intro hx
    by_contra hn
    rw [actual_of_nonpositive x (le_of_not_gt hn)] at hx
    exact lt_irrefl _ hx
  · intro hx
    rw [actual_of_nonnegative x hx.le,← cdf_zero]
    exact cdf_strictMono hx

theorem actual_lt_one (x : ℝ) : actual x < 1 :=
  max_lt (by norm_num) (cdf_lt_one x)

theorem actual_monotone : Monotone actual := by
  intro x y hxy
  exact max_le_max_left 0 (cdf_strictMono.monotone hxy)

@[fun_prop] theorem actual_measurable : Measurable actual := by
  unfold actual
  exact measurable_const.max cdf_measurable

theorem actual_measure (x : ℝ) : ProbabilityTheory.cdf (expMeasure 1) x = actual x := by
  by_cases hx : 0 ≤ x
  · rw [cdf_measure x hx,actual_of_nonnegative x hx]
  · rw [cdf_expMeasure_eq (by norm_num),ite_eq_right hx,
      actual_of_nonpositive x (lt_of_not_ge hx).le]

theorem ae_nonnegative : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
  rw [ae_iff]
  have he : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by
    ext x
    simp only [mem_ofPred_eq,mem_Iio,not_le]
  rw [he,measure_congr Iio_ae_eq_Iic,measure_nonpositive]

theorem actual_uniform_law : (expMeasure 1).map actual = Probability.uniformUnit.measure := by
  calc
    (expMeasure 1).map actual = (expMeasure 1).map cdf := by
      apply Measure.map_congr
      filter_upwards [ae_nonnegative] with x hx
      exact actual_of_nonnegative x hx
    _ = Probability.uniformUnit.measure := uniform_law

end Stochastic.ExponentialCDF
