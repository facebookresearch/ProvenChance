-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.Support
@[expose] public section

namespace Stochastic.ExponentialRateCDF
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

instance probability (r : ℝ) [Fact (0 < r)] : IsProbabilityMeasure (expMeasure r) :=
  isProbabilityMeasure_expMeasure Fact.out

instance nullSingleton (r : ℝ) : NullSingletonClass (expMeasure r) := by
  unfold expMeasure gammaMeasure
  infer_instance

/-- A strict extension of the positive-rate CDF. The actual CDF is zero on
the negative half-line and agrees with this extension on its support. -/
noncomputable def cdf (r x : ℝ) : ℝ := 1-Real.exp (-(r*x))

theorem cdf_zero (r : ℝ) : cdf r 0 = 0 := by simp [cdf]

theorem cdf_strictMono (r : ℝ) (hr : 0 < r) : StrictMono (cdf r) := by
  intro x y hxy
  have hmul : r*x < r*y := mul_lt_mul_of_pos_left hxy hr
  have h : Real.exp (-(r*y)) < Real.exp (-(r*x)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hmul)
  unfold cdf
  linarith

theorem cdf_lt_one (r x : ℝ) : cdf r x < 1 := by
  unfold cdf
  linarith [Real.exp_pos (-(r*x))]

theorem cdf_nonnegative (r : ℝ) (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ cdf r x := by
  unfold cdf
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hx)))

@[fun_prop] theorem cdf_measurable (r : ℝ) : Measurable (cdf r) := by
  unfold cdf
  fun_prop

theorem cdf_measure (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (expMeasure r) x = cdf r x := by
  rw [cdf_expMeasure_eq hr,ite_eq_left hx]
  rfl

noncomputable def quantile (r u : ℝ) : ℝ := -Real.log (1-u)/r

theorem cdf_quantile (r : ℝ) (hr : 0 < r) (u : ℝ) (hu : u < 1) :
    cdf r (quantile r u) = u := by
  have he : -(r*(-Real.log (1-u)/r)) = Real.log (1-u) := by
    field_simp [hr.ne']
  unfold cdf quantile
  rw [he,Real.exp_log (sub_pos.mpr hu)]
  ring

theorem quantile_nonnegative (r : ℝ) (hr : 0 < r) (u : ℝ)
    (h0 : 0 ≤ u) (h1 : u < 1) : 0 ≤ quantile r u := by
  apply (cdf_strictMono r hr).le_iff_le.mp
  rw [cdf_zero,cdf_quantile r hr u h1]
  exact h0

theorem measure_nonpositive (r : ℝ) (hr : 0 < r) : (expMeasure r) (Iic 0) = 0 := by
  let _ : Fact (0 < r) := ⟨hr⟩
  rw [← ofReal_cdf,cdf_measure r hr 0 (by norm_num),cdf_zero,ENNReal.ofReal_zero]

theorem uniform_law (r : ℝ) (hr : 0 < r) :
    (expMeasure r).map (cdf r) = Probability.uniformUnit.measure := by
  let _ : Fact (0 < r) := ⟨hr⟩
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply (cdf_measurable r) measurableSet_Iic]
  by_cases h0 : u ≤ 0
  · have hs : cdf r ⁻¹' Iic u ⊆ Iic 0 := by
      intro x hx
      apply (cdf_strictMono r hr).le_iff_le.mp
      rw [cdf_zero]
      exact hx.trans h0
    rw [measure_mono_null hs (measure_nonpositive r hr)]
    change 0 = (volume.restrict (Ico (0 : ℝ) 1)) (Iic u)
    rw [Measure.restrict_apply measurableSet_Iic]
    have hi : Iic u ∩ Ico (0 : ℝ) 1 ⊆ {0} := by
      intro x hx
      have hz : x = 0 := le_antisymm (hx.1.trans h0) hx.2.1
      simpa only [mem_singleton_iff] using hz
    exact (measure_mono_null hi (by simp)).symm
  by_cases h1 : 1 ≤ u
  · have he : cdf r ⁻¹' Iic u = univ := by
      ext x
      simp only [mem_preimage,mem_Iic,mem_univ,iff_true]
      exact (cdf_lt_one r x).le.trans h1
    rw [he,measure_univ]
    change 1 = (volume.restrict (Ico (0 : ℝ) 1)) (Iic u)
    rw [Measure.restrict_apply measurableSet_Iic,
      inter_eq_right.mpr (show Ico (0 : ℝ) 1 ⊆ Iic u from fun _ hx => hx.2.le.trans h1)]
    rw [Real.volume_Ico,sub_zero,ENNReal.ofReal_one]
  have hu0 : 0 < u := lt_of_not_ge h0
  have hu1 : u < 1 := lt_of_not_ge h1
  have hq := cdf_quantile r hr u hu1
  have he : cdf r ⁻¹' Iic u = Iic (quantile r u) := by
    ext x
    change cdf r x ≤ u ↔ x ≤ quantile r u
    constructor
    · intro hx
      exact (cdf_strictMono r hr).le_iff_le.mp (hx.trans_eq hq.symm)
    · intro hx
      exact ((cdf_strictMono r hr).monotone hx).trans_eq hq
  rw [he,← ofReal_cdf,cdf_measure r hr _ (quantile_nonnegative r hr u hu0.le hu1),hq]
  change ENNReal.ofReal u = (volume.restrict (Ico (0 : ℝ) 1)) (Iic u)
  rw [Measure.restrict_apply measurableSet_Iic]
  have hi : Iic u ∩ Ico (0 : ℝ) 1 = Icc 0 u := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.2.1,hx.1⟩
    · intro hx
      exact ⟨hx.2,hx.1,hx.2.trans_lt hu1⟩
  rw [hi,Real.volume_Icc,sub_zero]

/-- The actual CDF, including its zero plateau. -/
noncomputable def actual (r x : ℝ) : ℝ := max 0 (cdf r x)

theorem actual_nonnegative (r x : ℝ) : 0 ≤ actual r x := le_max_left _ _

theorem actual_of_nonnegative (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : 0 ≤ x) :
    actual r x = cdf r x := max_eq_right (cdf_nonnegative r hr hx)

theorem actual_of_nonpositive (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : x ≤ 0) :
    actual r x = 0 := by
  have h : cdf r x ≤ 0 := by
    simpa only [cdf_zero] using (cdf_strictMono r hr).monotone hx
  exact max_eq_left h

theorem actual_positive_iff (r : ℝ) (hr : 0 < r) (x : ℝ) :
    0 < actual r x ↔ 0 < x := by
  constructor
  · intro hx
    by_contra hn
    rw [actual_of_nonpositive r hr x (le_of_not_gt hn)] at hx
    exact lt_irrefl _ hx
  · intro hx
    rw [actual_of_nonnegative r hr x hx.le,← cdf_zero r]
    exact cdf_strictMono r hr hx

theorem actual_lt_one (r x : ℝ) : actual r x < 1 :=
  max_lt (by norm_num) (cdf_lt_one r x)

theorem actual_monotone (r : ℝ) (hr : 0 < r) : Monotone (actual r) := by
  intro x y hxy
  exact max_le_max_left 0 ((cdf_strictMono r hr).monotone hxy)

@[fun_prop] theorem actual_measurable (r : ℝ) : Measurable (actual r) := by
  unfold actual
  exact measurable_const.max (cdf_measurable r)

theorem actual_measure (r : ℝ) (hr : 0 < r) (x : ℝ) :
    ProbabilityTheory.cdf (expMeasure r) x = actual r x := by
  by_cases hx : 0 ≤ x
  · rw [cdf_measure r hr x hx,actual_of_nonnegative r hr x hx]
  · rw [cdf_expMeasure_eq hr,ite_eq_right hx,
      actual_of_nonpositive r hr x (lt_of_not_ge hx).le]

theorem ae_nonnegative (r : ℝ) (hr : 0 < r) : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  rw [ae_iff]
  have he : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by
    ext x
    simp only [mem_ofPred_eq,mem_Iio,not_le]
  rw [he,measure_congr Iio_ae_eq_Iic,measure_nonpositive r hr]

theorem actual_uniform_law (r : ℝ) (hr : 0 < r) :
    (expMeasure r).map (actual r) = Probability.uniformUnit.measure := by
  calc
    (expMeasure r).map (actual r) = (expMeasure r).map (cdf r) := by
      apply Measure.map_congr
      filter_upwards [ae_nonnegative r hr] with x hx
      exact actual_of_nonnegative r hr x hx
    _ = Probability.uniformUnit.measure := uniform_law r hr

theorem actual_scaled (r x : ℝ) : actual r x = ExponentialCDF.actual (r*x) := rfl

end Stochastic.ExponentialRateCDF
