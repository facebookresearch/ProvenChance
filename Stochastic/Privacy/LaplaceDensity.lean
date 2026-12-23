-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Privacy.MeasureTools
public import Stochastic.Sampling.Laplace.CDF
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section

namespace Stochastic.Privacy.Laplace
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The rate-one Laplace density, with respect to Lebesgue measure. -/
noncomputable def density (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-|x|) / 2)

@[fun_prop] theorem density_measurable : Measurable density := by
  unfold density
  fun_prop

theorem exponential_density :
    expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl

@[fun_prop] theorem exponential_density_measurable : Measurable (exponentialPDF 1) := by
  unfold exponentialPDF exponentialPDFReal
  fun_prop

/-- Identification with the existing mixture of genuine exponential laws.
At zero the mixture's pointwise density differs; its singleton is null. -/
theorem measure_density : LaplaceCDF.measure = volume.withDensity density := by
  have reflect : (expMeasure 1).map (fun x : ℝ => -x) =
      volume.withDensity (fun x => exponentialPDF 1 (-x)) := by
    rw [exponential_density]
    simpa using map_density_equiv (MeasurableEquiv.neg ℝ) volume volume
      (Measure.measurePreserving_neg volume) (exponentialPDF 1) exponential_density_measurable
  have negative_measurable : Measurable (fun x : ℝ => exponentialPDF 1 (-x)) :=
    exponential_density_measurable.comp measurable_neg
  have weighted_measurable : Measurable ((1 / 2 : ℝ≥0∞) • exponentialPDF 1) :=
    measurable_const.smul exponential_density_measurable
  rw [LaplaceCDF.measure, reflect, exponential_density,
    ← withDensity_smul (1 / 2 : ℝ≥0∞) exponential_density_measurable,
    ← withDensity_smul (1 / 2 : ℝ≥0∞) negative_measurable,
    ← withDensity_add_left weighted_measurable]
  apply withDensity_congr_ae
  have nonzero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [nonzero] with x hx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hp : 0 ≤ x
  · have hn : -x < 0 := neg_lt_zero.mpr (lt_of_le_of_ne hp hx.symm)
    rw [exponentialPDF_of_nonneg hp, exponentialPDF_of_neg hn,
      mul_zero, add_zero, LaplaceCDF.half_ofReal]
    simp only [one_mul]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    unfold density
    rw [abs_of_nonneg hp]
    congr 1
    ring
  · have hn : x < 0 := lt_of_not_ge hp
    rw [exponentialPDF_of_neg hn, exponentialPDF_of_nonneg (neg_nonneg.mpr hn.le),
      mul_zero, zero_add, LaplaceCDF.half_ofReal]
    simp only [one_mul, neg_neg]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    unfold density
    rw [abs_of_neg hn, neg_neg]
    congr 1
    ring

/-- Lebesgue translation transports the density by the inverse shift. -/
theorem shift_density (h : ℝ) :
    LaplaceCDF.measure.map (fun x => x + h) =
      volume.withDensity (fun x => density (x - h)) := by
  rw [measure_density]
  simpa [sub_eq_add_neg] using
    map_density_equiv (MeasurableEquiv.addRight h) volume volume
      (measurePreserving_add_right volume h) density density_measurable

/-- The pointwise likelihood ratio bound follows from the triangle inequality. -/
theorem density_shift_bound (h x : ℝ) :
    density x ≤ ENNReal.ofReal (Real.exp |h|) * density (x - h) := by
  have triangle : |x - h| ≤ |x| + |h| := abs_sub x h
  have exponential : Real.exp (-|x|) ≤ Real.exp |h| * Real.exp (-|x - h|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  unfold density
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- Eventwise dominance for the actual continuous Laplace measure.
This is an order on measures, so it covers every set. -/
theorem shift_bound (h : ℝ) :
    LaplaceCDF.measure ≤
      ENNReal.ofReal (Real.exp |h|) • LaplaceCDF.measure.map (fun x => x + h) := by
  have shifted_measurable : Measurable (fun x : ℝ => density (x - h)) :=
    density_measurable.comp (measurable_id.sub measurable_const)
  rw [shift_density, measure_density,
    ← withDensity_smul (ENNReal.ofReal (Real.exp |h|)) shifted_measurable]
  exact withDensity_mono (Filter.Eventually.of_forall (density_shift_bound h))

end Stochastic.Privacy.Laplace
