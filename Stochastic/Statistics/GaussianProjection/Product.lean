-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianShift.ProductDensity
public import Stochastic.Statistics.GaussianProjection.Basic
@[expose] public section

namespace Stochastic.GaussianProjection
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

@[fun_prop] theorem measurable_linear {n : Nat} (weights : Fin n → ℝ) : Measurable (linear weights) := by
  unfold linear
  fun_prop

theorem linear_add {n : Nat} (weights x shift : Fin n → ℝ) :
    linear weights (fun i => x i+shift i)=linear weights x+linear weights shift := by
  simp only [linear,mul_add,Finset.sum_add_distrib]

/-- Coordinate translation is the pushforward of the complete product law. -/
theorem productBase_map_shift {n : Nat} (shift : Fin n → ℝ) :
    (GaussianShift.productBase n).map (fun x i => x i+shift i)=GaussianShift.productShift shift := by
  unfold GaussianShift.productBase GaussianShift.productShift
  have h := Measure.pi_map_pi
    (μ := fun _ : Fin n => gaussianReal 0 (1 : ℝ≥0))
    (f := fun i (x : ℝ) => x+shift i) (fun _ => (by fun_prop))
  simpa only [gaussianReal_map_add_const,zero_add] using h

/-- Every translated multivariate projection is derived from its complete
coordinate law, including zero weights and a zero-dimensional vector. -/
theorem translated_linear_law {n : Nat} (weights shift : Fin n → ℝ) :
    (GaussianShift.productShift shift).map (linear weights)=
      gaussianReal (linear weights shift) ⟨energy weights,energy_nonnegative weights⟩ := by
  rw [← productBase_map_shift,Measure.map_map (by fun_prop) (by fun_prop)]
  have function : (linear weights) ∘ (fun x i => x i+shift i)=
      (fun z : ℝ => z+linear weights shift) ∘ (linear weights) := by
    funext x
    exact linear_add weights x shift
  rw [function,← Measure.map_map (by fun_prop) (by fun_prop)]
  have base_law : (GaussianShift.productBase n).map (linear weights)=
      gaussianReal 0 (⟨energy weights,energy_nonnegative weights⟩ : ℝ≥0) := linear_law weights
  rw [base_law]
  simpa only [zero_add] using (gaussianReal_map_add_const
    (μ := 0) (v := (⟨energy weights,energy_nonnegative weights⟩ : ℝ≥0)) (linear weights shift))

noncomputable def length {n : Nat} (shift : Fin n → ℝ) : ℝ := Real.sqrt (energy shift)

noncomputable def unit {n : Nat} (shift : Fin n → ℝ) : Fin n → ℝ := fun i => shift i/length shift

theorem length_squared {n : Nat} (shift : Fin n → ℝ) : (length shift)^2=energy shift :=
  Real.sq_sqrt (energy_nonnegative shift)

theorem unit_energy {n : Nat} (shift : Fin n → ℝ) (positive : 0<energy shift) : energy (unit shift)=1 := by
  have nonzero : energy shift≠0 := ne_of_gt positive
  simp only [energy,unit,div_pow,← Finset.sum_div]
  rw [length_squared]
  exact div_self nonzero

theorem unit_shift {n : Nat} (shift : Fin n → ℝ) (positive : 0<energy shift) :
    linear (unit shift) shift=length shift := by
  have nonzero : length shift≠0 := ne_of_gt (Real.sqrt_pos.mpr positive)
  simp only [linear,unit,div_mul_eq_mul_div,← Finset.sum_div]
  have squares : (∑ i, shift i*shift i)=energy shift := by
    simp only [energy,pow_two]
  rw [squares,← length_squared]
  field_simp

/-- The product likelihood ratio is the exponential of the linear score and
half the squared Euclidean length. -/
theorem product_density_exp {n : Nat} (shift x : Fin n → ℝ) :
    GaussianShift.productDensity shift x=Real.exp (linear shift x-energy shift/2) := by
  unfold GaussianShift.productDensity GaussianShift.density
  rw [← Real.exp_sum]
  congr 1
  simp only [linear,energy,Finset.sum_sub_distrib,Finset.sum_div]

end Stochastic.GaussianProjection
