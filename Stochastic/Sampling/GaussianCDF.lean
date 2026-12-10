-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.Uniform
public import Mathlib.Probability.CDF
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace Stochastic.GaussianCDF

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable def density (x : ℝ) : ℝ :=
  (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2)/2)

theorem density_eq : density = gaussianPDFReal 0 (1 : ℝ≥0) := by
  funext x
  simp only [density, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]

theorem density_positive (x : ℝ) : 0 < density x := by
  unfold density
  positivity

theorem density_even (x : ℝ) : density (-x) = density x := by simp only [density, neg_sq]

theorem density_integrable : Integrable density volume := by
  rw [density_eq]
  exact integrable_gaussianPDFReal _ _

theorem density_continuous : Continuous density := by unfold density; fun_prop

theorem density_integral : (∫ x, density x) = 1 := by
  rw [density_eq]
  exact integral_gaussianPDFReal_eq_one 0 (by simp)

theorem half_integral : (∫ x in Iic (0 : ℝ), density x) = 1/2 := by
  have he : (∫ x in Iic (0 : ℝ), density x) = ∫ x in Ioi (0 : ℝ), density x := by
    calc
      _ = ∫ x in Ioi (0 : ℝ), density (-x) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 density).symm
      _ = _ := by simp only [density_even]
  have h := density_integral
  rw [← integral_add_compl measurableSet_Ioi density_integrable, compl_Ioi, ← he] at h
  linarith

noncomputable def cdf : ℝ → ℝ := ProbabilityTheory.cdf (gaussianReal 0 (1 : ℝ≥0))

theorem cdf_density (x : ℝ) : cdf x = ∫ y in Iic x, density y := by
  rw [cdf, cdf_eq_real, measureReal_def,
    gaussianReal_apply_eq_integral 0 (by simp), ← density_eq,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      (fun y _ => (density_positive y).le))]

theorem cdf_integral (x : ℝ) : cdf x = 1/2 + ∫ y in (0 : ℝ)..x, density y := by
  have h := intervalIntegral.integral_Iic_sub_Iic
    (density_integrable.integrableOn (s := Iic (0 : ℝ)))
    (density_integrable.integrableOn (s := Iic x))
  rw [half_integral, ← cdf_density] at h
  linarith

theorem cdf_continuous : Continuous cdf := by
  have h := (intervalIntegral.continuous_primitive
    (fun a b => density_integrable.intervalIntegrable) 0).const_add (1/2 : ℝ)
  simpa only [← cdf_integral] using h

@[fun_prop] theorem cdf_measurable : Measurable cdf := cdf_continuous.measurable

theorem cdf_strictMono : StrictMono cdf := by
  intro x y hxy
  have hpos := intervalIntegral.integral_pos hxy density_continuous.continuousOn
    (fun z _ => (density_positive z).le) ⟨x, left_mem_Icc.mpr hxy.le, density_positive x⟩
  have he := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable.intervalIntegrable (a := 0) (b := x))
    (density_integrable.intervalIntegrable (a := x) (b := y))
  rw [cdf_integral x, cdf_integral y]
  linarith

theorem cdf_positive (x : ℝ) : 0 < cdf x :=
  lt_of_le_of_lt (cdf_nonneg _ (x-1)) (cdf_strictMono (by linarith : x-1 < x))

theorem cdf_lt_one (x : ℝ) : cdf x < 1 :=
  lt_of_lt_of_le (cdf_strictMono (by linarith : x < x+1)) (cdf_le_one _ (x+1))

theorem cdf_surjective (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : ∃ x, cdf x = u := by
  have hlo := (tendsto_cdf_atBot (gaussianReal 0 (1 : ℝ≥0))).eventually
    (gt_mem_nhds hu0)
  have hhi := (tendsto_cdf_atTop (gaussianReal 0 (1 : ℝ≥0))).eventually
    (lt_mem_nhds hu1)
  obtain ⟨a, ha⟩ := hlo.exists
  obtain ⟨b, hb⟩ := hhi.exists
  change cdf a < u at ha
  change u < cdf b at hb
  have hab : a ≤ b := by
    by_contra h
    have := cdf_strictMono (lt_of_not_ge h)
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab cdf_continuous.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, hx⟩

/-- The probability integral transform is proved for this Gaussian CDF, rather
than assumed as a sampler specification. -/
theorem uniform_law : (gaussianReal 0 (1 : ℝ≥0)).map cdf = Probability.uniformUnit.measure := by
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply cdf_measurable measurableSet_Iic]
  by_cases h0 : u ≤ 0
  · have he : cdf ⁻¹' Iic u = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact not_le.mpr ((cdf_positive x).trans_le' h0)
    rw [he, measure_empty]
    change 0 = (volume.restrict (Ico (0 : ℝ) 1)) (Iic u)
    rw [Measure.restrict_apply measurableSet_Iic]
    have hi : Iic u ∩ Ico (0 : ℝ) 1 ⊆ {0} := by
      intro x hx
      have : x = 0 := le_antisymm (hx.1.trans h0) hx.2.1
      simpa only [mem_singleton_iff] using this
    exact (measure_mono_null hi (by simp)).symm
  by_cases h1 : 1 ≤ u
  · have he : cdf ⁻¹' Iic u = univ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (cdf_lt_one x).le.trans h1
    rw [he, measure_univ]
    change 1 = (volume.restrict (Ico (0 : ℝ) 1)) (Iic u)
    rw [Measure.restrict_apply measurableSet_Iic,
      inter_eq_right.mpr (show Ico (0 : ℝ) 1 ⊆ Iic u from fun _ hx => hx.2.le.trans h1)]
    simp
  have hu0 : 0 < u := lt_of_not_ge h0
  have hu1 : u < 1 := lt_of_not_ge h1
  obtain ⟨x, hx⟩ := cdf_surjective u hu0 hu1
  have he : cdf ⁻¹' Iic u = Iic x := by
    ext z
    simp only [mem_preimage, mem_Iic, ← hx, cdf_strictMono.le_iff_le]
  rw [he, ← ofReal_cdf, show ProbabilityTheory.cdf (gaussianReal 0 (1 : ℝ≥0)) x = u from hx]
  change ENNReal.ofReal u = (volume.restrict (Ico (0 : ℝ) 1)) (Iic u)
  rw [Measure.restrict_apply measurableSet_Iic]
  have hi : Iic u ∩ Ico (0 : ℝ) 1 = Icc 0 u := by
    ext z
    simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
    constructor
    · intro h; exact ⟨h.2.1, h.1⟩
    · intro h; exact ⟨h.2, h.1, h.2.trans_lt hu1⟩
  rw [hi, Real.volume_Icc, sub_zero]

theorem cdf_neg (x : ℝ) : cdf (-x) = 1 - cdf x := by
  have h := intervalIntegral.integral_comp_neg (f := density) (a := (0 : ℝ)) (b := x)
  simp only [density_even, neg_zero] at h
  rw [intervalIntegral.integral_symm (f := density) (a := 0) (b := -x)] at h
  rw [cdf_integral, cdf_integral]
  linarith

theorem density_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : density y ≤ density x := by
  unfold density
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

theorem density_le_one (x : ℝ) : density x ≤ 1 := by
  unfold density
  have hs : 1 ≤ Real.sqrt (2*Real.pi) :=
    (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).mpr (by
    nlinarith [Real.pi_gt_three])
  have hc : (Real.sqrt (2*Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have he : Real.exp (-(x^2)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  exact (mul_le_mul hc he (Real.exp_pos _).le (by norm_num)).trans_eq (one_mul 1)

end Stochastic.GaussianCDF
