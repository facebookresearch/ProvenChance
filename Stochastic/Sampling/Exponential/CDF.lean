-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Probability.Distributions.Exponential
public import Stochastic.Sampling.GaussianCDF
@[expose] public section

namespace Stochastic.ExponentialCDF
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

instance probability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure (by norm_num)

instance nullSingleton : NullSingletonClass (expMeasure 1) := by
  unfold expMeasure gammaMeasure
  infer_instance

/-- A strict extension of the rate-one CDF; it agrees with the actual CDF
on the exponential measure's nonnegative support. -/
noncomputable def cdf (x : ℝ) : ℝ := 1-Real.exp (-x)

theorem cdf_zero : cdf 0 = 0 := by simp [cdf]

theorem cdf_strictMono : StrictMono cdf := by
  intro x y hxy
  have h : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  unfold cdf
  linarith

theorem cdf_lt_one (x : ℝ) : cdf x < 1 := by
  unfold cdf
  linarith [Real.exp_pos (-x)]

theorem cdf_nonnegative {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cdf x := by
  unfold cdf
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

@[fun_prop] theorem cdf_measurable : Measurable cdf := by
  unfold cdf
  fun_prop

theorem cdf_measure (x : ℝ) (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (expMeasure 1) x = cdf x := by
  rw [cdf_expMeasure_eq (by norm_num), ite_eq_left hx, one_mul]
  rfl

noncomputable def quantile (u : ℝ) : ℝ := -Real.log (1-u)

theorem cdf_quantile (u : ℝ) (hu : u < 1) : cdf (quantile u) = u := by
  unfold cdf quantile
  rw [neg_neg, Real.exp_log (sub_pos.mpr hu)]
  ring

theorem quantile_nonnegative (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) : 0 ≤ quantile u := by
  apply cdf_strictMono.le_iff_le.mp
  rw [cdf_zero,cdf_quantile u h1]
  exact h0

theorem measure_nonpositive : (expMeasure 1) (Iic 0) = 0 := by
  rw [← ofReal_cdf, cdf_measure 0 (by norm_num), cdf_zero, ENNReal.ofReal_zero]

/-- The uniform ticket law is derived from Mathlib's actual exponential
measure, rather than assumed as a sampler specification. -/
theorem uniform_law : (expMeasure 1).map cdf = Probability.uniformUnit.measure := by
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply cdf_measurable measurableSet_Iic]
  by_cases h0 : u ≤ 0
  · have hs : cdf ⁻¹' Iic u ⊆ Iic 0 := by
      intro x hx
      apply cdf_strictMono.le_iff_le.mp
      rw [cdf_zero]
      exact hx.trans h0
    rw [measure_mono_null hs measure_nonpositive]
    change 0 = (volume.restrict (Ico (0 : ℝ) 1)) (Iic u)
    rw [Measure.restrict_apply measurableSet_Iic]
    have hi : Iic u ∩ Ico (0 : ℝ) 1 ⊆ {0} := by
      intro x hx
      have hz : x = 0 := le_antisymm (hx.1.trans h0) hx.2.1
      simpa only [mem_singleton_iff] using hz
    exact (measure_mono_null hi (by simp)).symm
  by_cases h1 : 1 ≤ u
  · have he : cdf ⁻¹' Iic u = univ := by
      ext x
      simp only [mem_preimage,mem_Iic,mem_univ,iff_true]
      exact (cdf_lt_one x).le.trans h1
    rw [he,measure_univ]
    change 1 = (volume.restrict (Ico (0 : ℝ) 1)) (Iic u)
    rw [Measure.restrict_apply measurableSet_Iic,
      inter_eq_right.mpr (show Ico (0 : ℝ) 1 ⊆ Iic u from fun _ hx => hx.2.le.trans h1)]
    rw [Real.volume_Ico,sub_zero,ENNReal.ofReal_one]
  have hu0 : 0 < u := lt_of_not_ge h0
  have hu1 : u < 1 := lt_of_not_ge h1
  have hq := cdf_quantile u hu1
  have he : cdf ⁻¹' Iic u = Iic (quantile u) := by
    ext x
    change cdf x ≤ u ↔ x ≤ quantile u
    constructor
    · intro hx
      exact cdf_strictMono.le_iff_le.mp (hx.trans_eq hq.symm)
    · intro hx
      exact (cdf_strictMono.monotone hx).trans_eq hq
  rw [he,← ofReal_cdf,cdf_measure _ (quantile_nonnegative u hu0.le hu1),hq]
  change ENNReal.ofReal u = (volume.restrict (Ico (0 : ℝ) 1)) (Iic u)
  rw [Measure.restrict_apply measurableSet_Iic]
  have hi : Iic u ∩ Ico (0 : ℝ) 1 = Icc 0 u := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ico,mem_Icc]
    constructor
    · intro hx; exact ⟨hx.2.1,hx.1⟩
    · intro hx; exact ⟨hx.2,hx.1,hx.2.trans_lt hu1⟩
  rw [hi,Real.volume_Icc,sub_zero]

end Stochastic.ExponentialCDF
