-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.CDF
@[expose] public section

namespace Stochastic.LaplaceCDF
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The symmetric rate-one Laplace measure, constructed from two actual
Mathlib exponential laws. The two mixture weights are exactly one half. -/
noncomputable def measure : Measure ℝ :=
  (1/2 : ℝ≥0∞) • expMeasure 1 +
  (1/2 : ℝ≥0∞) • (expMeasure 1).map (fun x : ℝ => -x)

theorem half_ofReal : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2 : ℝ) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

instance probability : IsProbabilityMeasure measure where
  measure_univ := by
    simp only [measure,add_apply,smul_apply,smul_eq_mul]
    rw [Measure.map_apply measurable_neg MeasurableSet.univ]
    simp only [preimage_univ,measure_univ,mul_one]
    rw [half_ofReal,← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]
    norm_num

instance nullSingleton : NullSingletonClass measure where
  measure_singleton x := by
    simp only [measure,add_apply,smul_apply,smul_eq_mul]
    rw [Measure.map_apply measurable_neg (measurableSet_singleton x)]
    have hp : (fun y : ℝ => -y) ⁻¹' {x} = {-x} := by
      ext y
      simp only [mem_preimage,mem_singleton_iff]
      exact neg_eq_iff_eq_neg
    rw [hp]
    simp

/-- The continuous, strictly increasing Laplace CDF. -/
noncomputable def cdf (x : ℝ) : ℝ :=
  if x < 0 then Real.exp x/2 else 1-Real.exp (-x)/2

theorem cdf_zero : cdf 0 = 1/2 := by norm_num [cdf]

@[fun_prop] theorem cdf_measurable : Measurable cdf := by
  unfold cdf
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (by fun_prop) (by fun_prop)

theorem exp_measure_Iic (x : ℝ) :
    (expMeasure 1) (Iic x) =
      ENNReal.ofReal (if 0 ≤ x then 1-Real.exp (-x) else 0) := by
  rw [← ofReal_cdf,cdf_expMeasure_eq (by norm_num),one_mul]

theorem exp_measure_Ici (x : ℝ) :
    (expMeasure 1) (Ici x) =
      if 0 ≤ x then ENNReal.ofReal (Real.exp (-x)) else 1 := by
  have he : (expMeasure 1) (Iio x) = (expMeasure 1) (Iic x) :=
    measure_congr Iio_ae_eq_Iic
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),he,
      measure_univ,exp_measure_Iic]
  by_cases hx : 0 ≤ x
  · simp only [hx,ite_true]
    have hnonnegative : 0 ≤ 1-Real.exp (-x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 hnonnegative]
    congr 1
    ring
  · simp [hx]

theorem measure_Iic (x : ℝ) : measure (Iic x) = ENNReal.ofReal (cdf x) := by
  simp only [measure,add_apply,smul_apply,smul_eq_mul]
  rw [Measure.map_apply measurable_neg measurableSet_Iic]
  have hp : (fun y : ℝ => -y) ⁻¹' Iic x = Ici (-x) := by
    ext y
    simp only [mem_preimage,mem_Iic,mem_Ici]
    exact neg_le
  rw [hp,exp_measure_Iic,exp_measure_Ici]
  by_cases hx : x < 0
  · have hn : ¬ 0 ≤ x := not_le.mpr hx
    have hp : 0 ≤ -x := by linarith
    simp only [hn,hp,ite_false,ite_true,ENNReal.ofReal_zero,mul_zero,
      zero_add,neg_neg,cdf,hx]
    rw [half_ofReal,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
    congr 1
    ring
  · have hn : 0 ≤ x := le_of_not_gt hx
    have ht : (if 0 ≤ -x then ENNReal.ofReal (Real.exp x) else 1) = 1 := by
      split_ifs with hp
      · have hz : x = 0 := by linarith
        simp [hz]
      · rfl
    simp only [hn,ite_true,neg_neg,cdf,hx,ite_false]
    rw [ht,mul_one]
    have hnonnegative : 0 ≤ 1-Real.exp (-x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn))
    rw [half_ofReal,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hnonnegative) (by norm_num)]
    congr 1
    ring

theorem cdf_strictMono : StrictMono cdf := by
  intro x y hxy
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · simp only [cdf,hx,hy,ite_true]
      exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hxy) (by norm_num)
    · have hex : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
      have hey : Real.exp (-y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_not_gt hy))
      simp only [cdf,hx,hy,ite_true,ite_false]
      linarith
  · have hy : ¬ y < 0 := not_lt.mpr ((le_of_not_gt hx).trans hxy.le)
    have h : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
    simp only [cdf,hx,hy,ite_false]
    linarith

theorem cdf_positive (x : ℝ) : 0 < cdf x := by
  by_cases hx : x < 0
  · simp only [cdf,hx,ite_true]
    positivity
  · have h : Real.exp (-x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_not_gt hx))
    simp only [cdf,hx,ite_false]
    linarith

theorem cdf_lt_one (x : ℝ) : cdf x < 1 := by
  by_cases hx : x < 0
  · have h : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
    simp only [cdf,hx,ite_true]
    linarith
  · simp only [cdf,hx,ite_false]
    linarith [Real.exp_pos (-x)]

theorem cdf_measure (x : ℝ) : ProbabilityTheory.cdf measure x = cdf x := by
  rw [cdf_eq_real,measureReal_def,measure_Iic,
    ENNReal.toReal_ofReal (cdf_positive x).le]

noncomputable def quantile (u : ℝ) : ℝ :=
  if u < 1/2 then Real.log (2*u) else -Real.log (2*(1-u))

theorem cdf_quantile (u : ℝ) (h0 : 0 < u) (h1 : u < 1) :
    cdf (quantile u) = u := by
  unfold quantile
  split_ifs with hh
  · have hpositive : 0 < 2*u := by positivity
    have hlog : Real.log (2*u) < 0 := Real.log_neg hpositive (by linarith)
    unfold cdf
    rw [ite_eq_left hlog,Real.exp_log hpositive]
    ring
  · have hpositive : 0 < 2*(1-u) := by positivity
    have hlog : 0 ≤ -Real.log (2*(1-u)) :=
      neg_nonneg.mpr (Real.log_nonpos hpositive.le (by linarith))
    unfold cdf
    rw [ite_eq_right (not_lt.mpr hlog),neg_neg,Real.exp_log hpositive]
    ring

/-- The CDF maps the constructed Laplace measure to the actual uniform law.
No distributional assertion is assumed about an executable sampler. -/
theorem uniform_law : measure.map cdf = Probability.uniformUnit.measure := by
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply cdf_measurable measurableSet_Iic]
  by_cases h0 : u ≤ 0
  · have he : cdf ⁻¹' Iic u = ∅ := by
      ext x
      change cdf x ≤ u ↔ False
      constructor
      · intro hx
        linarith [cdf_positive x]
      · exact False.elim
    rw [he,measure_empty]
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
  have hq := cdf_quantile u hu0 hu1
  have he : cdf ⁻¹' Iic u = Iic (quantile u) := by
    ext x
    change cdf x ≤ u ↔ x ≤ quantile u
    constructor
    · intro hx
      exact cdf_strictMono.le_iff_le.mp (hx.trans_eq hq.symm)
    · intro hx
      exact (cdf_strictMono.monotone hx).trans_eq hq
  rw [he,← ofReal_cdf,cdf_measure,hq]
  change ENNReal.ofReal u = (volume.restrict (Ico (0 : ℝ) 1)) (Iic u)
  rw [Measure.restrict_apply measurableSet_Iic]
  have hi : Iic u ∩ Ico (0 : ℝ) 1 = Icc 0 u := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ico,mem_Icc]
    constructor
    · intro hx; exact ⟨hx.2.1,hx.1⟩
    · intro hx; exact ⟨hx.2,hx.1,hx.2.trans_lt hu1⟩
  rw [hi,Real.volume_Icc,sub_zero]

end Stochastic.LaplaceCDF
