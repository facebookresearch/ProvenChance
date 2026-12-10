-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianShift.Threshold
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section

namespace Stochastic.GaussianShift
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

noncomputable def productBase (n : Nat) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 (1 : ℝ≥0))

noncomputable def productShift {n : Nat} (shift : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => gaussianReal (shift i) (1 : ℝ≥0))

noncomputable def productDensity {n : Nat} (shift x : Fin n → ℝ) : ℝ :=
  ∏ i, density (shift i) (x i)

instance productBase_probability (n : Nat) : IsProbabilityMeasure (productBase n) := by
  unfold productBase
  infer_instance

instance productShift_probability {n : Nat} (shift : Fin n → ℝ) : IsProbabilityMeasure (productShift shift) := by
  unfold productShift
  infer_instance

@[fun_prop] theorem measurable_productDensity {n : Nat} (shift : Fin n → ℝ) :
    Measurable (productDensity shift) := by
  unfold productDensity density
  fun_prop

theorem integrable_productDensity {n : Nat} (shift : Fin n → ℝ) :
    Integrable (productDensity shift) (productBase n) :=
  Integrable.fintype_prod (fun i => integrable_density (shift i))

theorem productDensity_positive {n : Nat} (shift x : Fin n → ℝ) : 0<productDensity shift x :=
  Finset.prod_pos (fun _ _ => density_positive _ _)

theorem ofReal_finite_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (nonnegative : ∀ i∈s, 0≤f i) : ENNReal.ofReal (∏ i∈s, f i)=∏ i∈s, ENNReal.ofReal (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,
        ENNReal.ofReal_mul (nonnegative i (Finset.mem_insert_self i s)),
        ih (fun j hj => nonnegative j (Finset.mem_insert_of_mem hj))]

/-- The entire multivariate translated Gaussian has the product likelihood
ratio, derived from coordinate Gaussian laws and finite-product Fubini. -/
theorem productShift_eq_withDensity {n : Nat} (shift : Fin n → ℝ) :
    productShift shift=(productBase n).withDensity (fun x => ENNReal.ofReal (productDensity shift x)) := by
  unfold productShift
  apply Measure.pi_eq
  intro sets measurable
  rw [withDensity_apply _ (MeasurableSet.univ_pi measurable),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_productDensity shift).restrict
      (ae_of_all _ (fun x => (productDensity_positive shift x).le))]
  change ENNReal.ofReal (∫ x, ∏ i, density (shift i) (x i)
    ∂((Measure.pi fun _ : Fin n => gaussianReal 0 (1 : ℝ≥0)).restrict (univ.pi sets))) = _
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod,
    ofReal_finite_prod _ _ (fun i _ => integral_nonneg (fun x => (density_positive (shift i) x).le))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← event_real_eq_integral (shift i) (sets i) (measurable i),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Stochastic.GaussianShift
