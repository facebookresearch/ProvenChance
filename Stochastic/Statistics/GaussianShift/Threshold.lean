-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianShift.Density
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section

namespace Stochastic.GaussianShift
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The derived likelihood ratio is integrable under the reference Gaussian.
This follows from the translated probability measure rather than an
integrability hypothesis about the classifier or the noise source. -/
theorem integrable_density (shift : ℝ) : Integrable (density shift) (gaussianReal 0 (1 : ℝ≥0)) := by
  have probability : IsProbabilityMeasure ((gaussianReal 0 (1 : ℝ≥0)).withDensity
      (fun x => ENNReal.ofReal (density shift x))) := by
    rw [← measure_eq_withDensity shift]
    infer_instance
  have constant : Integrable (fun _ : ℝ => (1 : ℝ)) ((gaussianReal 0 (1 : ℝ≥0)).withDensity
      (fun x => ENNReal.ofReal (density shift x))) := integrable_const 1
  have h := (integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp constant
  simpa only [smul_eq_mul,mul_one,ENNReal.toReal_ofReal (density_positive shift _).le] using h

theorem event_real_eq_integral (shift : ℝ) (event : Set ℝ) (measurable : MeasurableSet event) :
    (gaussianReal shift (1 : ℝ≥0)).real event=∫ x in event, density shift x ∂(gaussianReal 0 1) := by
  rw [measure_eq_withDensity,withDensity_real_apply _ measurable,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_density shift).restrict
      (ae_of_all _ (fun x => (density_positive shift x).le)),ENNReal.toReal_ofReal]
  exact integral_nonneg (fun x => (density_positive shift x).le)

/-- The exact one-dimensional Gaussian Neyman–Pearson lower bound. Any
measurable event at least as probable as the reference halfspace has at least
the translated halfspace probability, for every nonnegative shift. -/
theorem lower_event (shift threshold : ℝ) (nonnegative : 0≤shift)
    (event : Set ℝ) (measurable : MeasurableSet event)
    (mass : GaussianCDF.cdf threshold ≤ (gaussianReal 0 (1 : ℝ≥0)).real event) :
    GaussianCDF.cdf (threshold-shift) ≤ (gaussianReal shift (1 : ℝ≥0)).real event := by
  have inside : ∀ x∈Iic threshold, density shift x≤density shift threshold := by
    intro x hx
    unfold density
    apply Real.exp_le_exp.mpr
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hx nonnegative) _
  have outside : ∀ x∉Iic threshold, density shift threshold≤density shift x := by
    intro x hx
    unfold density
    apply Real.exp_le_exp.mpr
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hx)) nonnegative) _
  have reference (t : ℝ) : (gaussianReal 0 (1 : ℝ≥0)).real (Iic t)=GaussianCDF.cdf t := by
    rw [GaussianCDF.cdf,cdf_eq_real]
  have translated : (gaussianReal shift (1 : ℝ≥0)).real (Iic threshold)=GaussianCDF.cdf (threshold-shift) := by
    have hmap : (gaussianReal 0 (1 : ℝ≥0)).map (fun x : ℝ => x+shift)=gaussianReal shift 1 := by
      simpa only [zero_add] using (gaussianReal_map_add_const (μ := 0) (v := (1 : ℝ≥0)) shift)
    rw [← hmap,map_measureReal_apply (by fun_prop) measurableSet_Iic]
    have h : (fun x : ℝ => x+shift) ⁻¹' Iic threshold=Iic (threshold-shift) := by
      ext x
      simp only [mem_preimage,mem_Iic]
      constructor <;> intro hx <;> linarith
    rw [h,reference]
  have h := NeymanPearson.lower_likelihood_threshold (gaussianReal 0 (1 : ℝ≥0))
    (density shift) (integrable_density shift) (density shift threshold) (density_positive shift threshold).le
    event (Iic threshold) measurable measurableSet_Iic inside outside ((reference threshold).trans_le mass)
  rw [← event_real_eq_integral shift event measurable,
    ← event_real_eq_integral shift (Iic threshold) measurableSet_Iic,translated] at h
  exact h

end Stochastic.GaussianShift
