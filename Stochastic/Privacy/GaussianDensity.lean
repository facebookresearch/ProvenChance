-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Privacy.MeasureTools
public import Mathlib.Probability.Distributions.Gaussian.Real
@[expose] public section

namespace Stochastic.Privacy.Gaussian
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Privacy loss on a radius-bounded Gaussian noise event. -/
noncomputable def epsilon (sensitivity radius variance : ℝ) : ℝ :=
  (sensitivity * radius + sensitivity ^ 2 / 2) / variance

theorem real_density_bound (q q' : ℝ) (v : ℝ≥0) (positive : 0 < (v : ℝ))
    (sensitivity radius : ℝ) (sensitivity_nonnegative : 0 ≤ sensitivity)
    (radius_nonnegative : 0 ≤ radius) (adjacent : |q - q'| ≤ sensitivity)
    (x : ℝ) (inside : |x - q| ≤ radius) :
    gaussianPDFReal q v x ≤ Real.exp (epsilon sensitivity radius v) * gaussianPDFReal q' v x := by
  have product : (x - q) * (q - q') ≤ radius * sensitivity := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul inside adjacent (abs_nonneg _) radius_nonnegative
  have square : (q - q') ^ 2 ≤ sensitivity ^ 2 := by
    simpa only [sq_abs] using
      ((sq_le_sq₀ (abs_nonneg (q - q')) sensitivity_nonnegative).mpr adjacent)
  have numerator : (x - q') ^ 2 - (x - q) ^ 2 ≤
      2 * (sensitivity * radius) + sensitivity ^ 2 := by nlinarith
  have privacy_loss : -(x - q) ^ 2 / (2 * (v : ℝ)) ≤
      epsilon sensitivity radius v + (-(x - q') ^ 2 / (2 * v)) := by
    calc
      -(x - q) ^ 2 / (2 * (v : ℝ)) ≤
          (2 * (sensitivity * radius) + sensitivity ^ 2 - (x - q') ^ 2) / (2 * v) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by
        unfold epsilon
        field_simp [positive.ne']
        ring
  have exp_bound := Real.exp_le_exp.mpr privacy_loss
  rw [Real.exp_add] at exp_bound
  unfold gaussianPDFReal
  calc
    (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - q) ^ 2 / (2 * v)) ≤
        (Real.sqrt (2 * Real.pi * v))⁻¹ *
          (Real.exp (epsilon sensitivity radius v) * Real.exp (-(x - q') ^ 2 / (2 * v))) :=
      mul_le_mul_of_nonneg_left exp_bound (by positivity)
    _ = _ := by ring

theorem density_bound (q q' : ℝ) (v : ℝ≥0) (positive : 0 < (v : ℝ))
    (sensitivity radius : ℝ) (sensitivity_nonnegative : 0 ≤ sensitivity)
    (radius_nonnegative : 0 ≤ radius) (adjacent : |q - q'| ≤ sensitivity)
    (x : ℝ) (inside : |x - q| ≤ radius) :
    gaussianPDF q v x ≤ ENNReal.ofReal (Real.exp (epsilon sensitivity radius v)) *
      gaussianPDF q' v x := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal
    (real_density_bound q q' v positive sensitivity radius sensitivity_nonnegative
      radius_nonnegative adjacent x inside)

/-- Splitting off an exceptional noise event gives an eventwise privacy bound
with its actual Gaussian probability as the additive error. -/
theorem measure_bound_exception (q q' : ℝ) (v : ℝ≥0) (positive : 0 < (v : ℝ))
    (sensitivity radius : ℝ) (sensitivity_nonnegative : 0 ≤ sensitivity)
    (radius_nonnegative : 0 ≤ radius) (adjacent : |q - q'| ≤ sensitivity)
    (event : Set ℝ) (measurable : MeasurableSet event) :
    gaussianReal q v event ≤
      ENNReal.ofReal (Real.exp (epsilon sensitivity radius v)) * gaussianReal q' v event +
        gaussianReal q v {x | radius < |x - q|} := by
  let bad : Set ℝ := {x | radius < |x - q|}
  let good := event \ bad
  have bad_measurable : MeasurableSet bad := by
    exact measurableSet_lt measurable_const (by fun_prop)
  have good_measurable : MeasurableSet good := measurable.diff bad_measurable
  have nonzero : v ≠ 0 := by exact_mod_cast positive.ne'
  have good_bound : gaussianReal q v good ≤
      ENNReal.ofReal (Real.exp (epsilon sensitivity radius v)) * gaussianReal q' v good := by
    rw [gaussianReal_apply q nonzero, gaussianReal_apply q' nonzero,
      ← lintegral_const_mul _ (measurable_gaussianPDF q' v)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem good_measurable] with x inside
    apply density_bound q q' v positive sensitivity radius sensitivity_nonnegative
      radius_nonnegative adjacent x
    exact le_of_not_gt inside.2
  have covered : event ⊆ good ∪ bad := by
    intro x present
    by_cases exceptional : x ∈ bad
    · exact Or.inr exceptional
    · exact Or.inl ⟨present, exceptional⟩
  calc
    gaussianReal q v event ≤ gaussianReal q v (good ∪ bad) := measure_mono covered
    _ ≤ gaussianReal q v good + gaussianReal q v bad := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (epsilon sensitivity radius v)) *
        gaussianReal q' v good + gaussianReal q v bad := add_le_add good_bound le_rfl
    _ ≤ _ := add_le_add (mul_le_mul_right
      (measure_mono (Set.sdiff_subset : good ⊆ event)) _) le_rfl

end Stochastic.Privacy.Gaussian
