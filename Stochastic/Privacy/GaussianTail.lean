-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Probability.Distributions.Gaussian.Real
@[expose] public section

namespace Stochastic.Privacy.Gaussian
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem upper_tail (q : ℝ) (v : ℝ≥0) (positive : 0 < (v : ℝ))
    (radius : ℝ) (nonnegative : 0 ≤ radius) :
    gaussianReal q v {x | q + radius ≤ x} ≤
      ENNReal.ofReal (Real.exp (-(radius ^ 2) / (2 * v))) := by
  have bound := measure_ge_le_exp_mul_mgf (μ := gaussianReal q v) (X := fun x : ℝ => x)
    (q + radius) (div_nonneg nonnegative positive.le)
    (integrable_exp_mul_gaussianReal (radius / v))
  rw [mgf_fun_id_gaussianReal] at bound
  have exponent : -(radius / (v : ℝ)) * (q + radius) +
      (q * (radius / v) + v * (radius / v) ^ 2 / 2) =
      -(radius ^ 2) / (2 * v) := by
    field_simp [positive.ne']
    ring
  rw [← Real.exp_add, exponent] at bound
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal bound

theorem lower_tail (q : ℝ) (v : ℝ≥0) (positive : 0 < (v : ℝ))
    (radius : ℝ) (nonnegative : 0 ≤ radius) :
    gaussianReal q v {x | x ≤ q - radius} ≤
      ENNReal.ofReal (Real.exp (-(radius ^ 2) / (2 * v))) := by
  have bound := measure_le_le_exp_mul_mgf (μ := gaussianReal q v) (X := fun x : ℝ => x)
    (q - radius) (neg_nonpos.mpr (div_nonneg nonnegative positive.le))
    (integrable_exp_mul_gaussianReal (-(radius / v)))
  rw [mgf_fun_id_gaussianReal] at bound
  have exponent : -(-(radius / (v : ℝ))) * (q - radius) +
      (q * (-(radius / v)) + v * (-(radius / v)) ^ 2 / 2) =
      -(radius ^ 2) / (2 * v) := by
    field_simp [positive.ne']
    ring
  rw [← Real.exp_add, exponent] at bound
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal bound

/-- A two-sided Chernoff bound for the actual Gaussian law. -/
theorem absolute_tail (q : ℝ) (v : ℝ≥0) (positive : 0 < (v : ℝ))
    (radius : ℝ) (nonnegative : 0 ≤ radius) :
    gaussianReal q v {x | radius < |x - q|} ≤
      2 * ENNReal.ofReal (Real.exp (-(radius ^ 2) / (2 * v))) := by
  have covered : {x : ℝ | radius < |x - q|} ⊆
      {x | q + radius ≤ x} ∪ {x | x ≤ q - radius} := by
    intro x large
    change radius < |x - q| at large
    rcases lt_abs.mp large with high | low
    · exact Or.inl (by change q + radius ≤ x; linarith)
    · exact Or.inr (by change x ≤ q - radius; linarith)
  calc
    gaussianReal q v {x | radius < |x - q|} ≤
        gaussianReal q v ({x | q + radius ≤ x} ∪ {x | x ≤ q - radius}) := measure_mono covered
    _ ≤ gaussianReal q v {x | q + radius ≤ x} +
        gaussianReal q v {x | x ≤ q - radius} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(radius ^ 2) / (2 * v))) +
        ENNReal.ofReal (Real.exp (-(radius ^ 2) / (2 * v))) :=
      add_le_add (upper_tail q v positive radius nonnegative)
        (lower_tail q v positive radius nonnegative)
    _ = _ := (two_mul _).symm

end Stochastic.Privacy.Gaussian
