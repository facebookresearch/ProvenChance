-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianProjection.Product
@[expose] public section

namespace Stochastic.GaussianProjection
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

theorem linear_unit_scale {n : Nat} (shift x : Fin n → ℝ) (positive : 0<energy shift) :
    linear shift x=length shift*linear (unit shift) x := by
  have nonzero : length shift≠0 := ne_of_gt (Real.sqrt_pos.mpr positive)
  simp only [linear,unit,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem product_event_real {n : Nat} (shift : Fin n → ℝ) (event : Set (Fin n → ℝ))
    (measurable : MeasurableSet event) :
    (GaussianShift.productShift shift).real event=
      ∫ x in event, GaussianShift.productDensity shift x ∂(GaussianShift.productBase n) := by
  rw [GaussianShift.productShift_eq_withDensity,withDensity_real_apply _ measurable,
    ← ofReal_integral_eq_lintegral_ofReal (GaussianShift.integrable_productDensity shift).restrict
      (ae_of_all _ (fun x => (GaussianShift.productDensity_positive shift x).le)),ENNReal.toReal_ofReal]
  exact integral_nonneg (fun x => (GaussianShift.productDensity_positive shift x).le)

theorem unit_reference_law {n : Nat} (shift : Fin n → ℝ) (positive : 0<energy shift) :
    (GaussianShift.productBase n).map (linear (unit shift))=gaussianReal 0 (1 : ℝ≥0) := by
  have h := linear_law (unit shift)
  have variance : (⟨energy (unit shift),energy_nonnegative (unit shift)⟩ : ℝ≥0)=1 := by
    apply Subtype.ext
    exact unit_energy shift positive
  rw [variance] at h
  exact h

theorem unit_translated_law {n : Nat} (shift : Fin n → ℝ) (positive : 0<energy shift) :
    (GaussianShift.productShift shift).map (linear (unit shift))=
      gaussianReal (length shift) (1 : ℝ≥0) := by
  have h := translated_linear_law (unit shift) shift
  have variance : (⟨energy (unit shift),energy_nonnegative (unit shift)⟩ : ℝ≥0)=1 := by
    apply Subtype.ext
    exact unit_energy shift positive
  rw [variance,unit_shift shift positive] at h
  exact h

/-- The exact multivariate Gaussian Neyman–Pearson lower bound. The shift is
arbitrary: its direction, product density and projection laws are derived,
and the sole geometric quantity is its Euclidean length. -/
theorem lower_event_positive {n : Nat} (shift : Fin n → ℝ) (positive : 0<energy shift)
    (threshold : ℝ) (event : Set (Fin n → ℝ)) (measurable : MeasurableSet event)
    (mass : GaussianCDF.cdf threshold≤(GaussianShift.productBase n).real event) :
    GaussianCDF.cdf (threshold-length shift)≤(GaussianShift.productShift shift).real event := by
  let region : Set (Fin n → ℝ) := (linear (unit shift)) ⁻¹' Iic threshold
  have region_measurable : MeasurableSet region :=
    measurable_linear (unit shift) measurableSet_Iic
  let cutoff := Real.exp (length shift*threshold-energy shift/2)
  have reference : (GaussianShift.productBase n).real region=GaussianCDF.cdf threshold := by
    rw [← map_measureReal_apply (measurable_linear (unit shift)) measurableSet_Iic,
      unit_reference_law shift positive,GaussianCDF.cdf,cdf_eq_real]
  have translated : (GaussianShift.productShift shift).real region=GaussianCDF.cdf (threshold-length shift) := by
    rw [← map_measureReal_apply (measurable_linear (unit shift)) measurableSet_Iic,
      unit_translated_law shift positive]
    have hmap : (gaussianReal 0 (1 : ℝ≥0)).map (fun x : ℝ => x+length shift)=
        gaussianReal (length shift) (1 : ℝ≥0) := by
      simpa only [zero_add] using (gaussianReal_map_add_const (μ := 0) (v := (1 : ℝ≥0)) (length shift))
    rw [← hmap,map_measureReal_apply (by fun_prop) measurableSet_Iic]
    have preimage : (fun x : ℝ => x+length shift) ⁻¹' Iic threshold=Iic (threshold-length shift) := by
      ext x
      simp only [mem_preimage,mem_Iic]
      constructor <;> intro hx <;> linarith
    rw [preimage,GaussianCDF.cdf,cdf_eq_real]
  have inside : ∀ x∈region, GaussianShift.productDensity shift x≤cutoff := by
    intro x hx
    rw [product_density_exp,linear_unit_scale shift x positive]
    apply Real.exp_le_exp.mpr
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)) _
  have outside : ∀ x∉region, cutoff≤GaussianShift.productDensity shift x := by
    intro x hx
    rw [product_density_exp,linear_unit_scale shift x positive]
    apply Real.exp_le_exp.mpr
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hx)) (Real.sqrt_nonneg _)) _
  have h := NeymanPearson.lower_likelihood_threshold (GaussianShift.productBase n)
    (GaussianShift.productDensity shift) (GaussianShift.integrable_productDensity shift)
    cutoff (Real.exp_pos _).le event region measurable region_measurable inside outside
    (reference.trans_le mass)
  rw [← product_event_real shift event measurable,← product_event_real shift region region_measurable,
    translated] at h
  exact h

/-- The complete all-event bound includes zero shifts and zero dimensions. -/
theorem lower_event {n : Nat} (shift : Fin n → ℝ) (threshold : ℝ)
    (event : Set (Fin n → ℝ)) (measurable : MeasurableSet event)
    (mass : GaussianCDF.cdf threshold≤(GaussianShift.productBase n).real event) :
    GaussianCDF.cdf (threshold-length shift)≤(GaussianShift.productShift shift).real event := by
  by_cases positive : 0<energy shift
  · exact lower_event_positive shift positive threshold event measurable mass
  · have zero : energy shift=0 := le_antisymm (le_of_not_gt positive) (energy_nonnegative shift)
    have shift_zero : shift=(fun _ => 0) := by
      funext i
      have bound := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => sq_nonneg (shift j)) (Finset.mem_univ i)
      change (shift i)^2≤energy shift at bound
      rw [zero] at bound
      nlinarith [sq_nonneg (shift i)]
    have len_zero : length shift=0 := by rw [length,zero,Real.sqrt_zero]
    rw [len_zero,sub_zero,shift_zero]
    exact mass

end Stochastic.GaussianProjection
