-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianProjection.Threshold
public import Stochastic.Sampling.GaussianVector
@[expose] public section

namespace Stochastic.GaussianSmoothing
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

noncomputable def affine {n : Nat} (center : Fin n → ℝ) (sigma : ℝ) (noise : Fin n → ℝ) : Fin n → ℝ :=
  fun i => center i+sigma*noise i

noncomputable def observe {n classes : Nat} (center : Fin n → ℝ) (sigma : ℝ)
    (classifier : (Fin n → Float) → Fin classes) (noise : Fin n → ℝ) : Fin classes :=
  classifier (GaussianVector.round (affine center sigma noise))

@[fun_prop] theorem measurable_observe {n classes : Nat} (center : Fin n → ℝ) (sigma : ℝ)
    (classifier : (Fin n → Float) → Fin classes) : Measurable (observe center sigma classifier) := by
  unfold observe affine
  fun_prop

/-- Ideal smoothing rounds the complete centered Gaussian coordinate once. -/
noncomputable def law {n classes : Nat} (center : Fin n → ℝ) (sigma : ℝ)
    (classifier : (Fin n → Float) → Fin classes) : Measure (Fin classes) :=
  (GaussianShift.productBase n).map (observe center sigma classifier)

instance probability {n classes : Nat} (center : Fin n → ℝ) (sigma : ℝ)
    (classifier : (Fin n → Float) → Fin classes) : IsProbabilityMeasure (law center sigma classifier) := by
  unfold law
  infer_instance

noncomputable def normalized {n : Nat} (shift : Fin n → ℝ) (sigma : ℝ) : Fin n → ℝ := fun i => shift i/sigma

theorem normalized_length {n : Nat} (shift : Fin n → ℝ) (sigma : ℝ) (positive : 0<sigma) :
    GaussianProjection.length (normalized shift sigma)=GaussianProjection.length shift/sigma := by
  have energy : GaussianProjection.energy (normalized shift sigma)=GaussianProjection.energy shift/sigma^2 := by
    simp only [GaussianProjection.energy,normalized,div_pow,Finset.sum_div]
  rw [GaussianProjection.length,energy,Real.sqrt_div (GaussianProjection.energy_nonnegative shift),Real.sqrt_sq positive.le]
  rfl

/-- Translation through the complete continuous Gaussian happens before
rounding, even at midpoint ties, overflow boundaries and subnormal cells. -/
theorem shifted_law {n classes : Nat} (center shift : Fin n → ℝ) (sigma : ℝ) (positive : 0<sigma)
    (classifier : (Fin n → Float) → Fin classes) :
    (GaussianShift.productShift (normalized shift sigma)).map (observe center sigma classifier)=
      law (fun i => center i+shift i) sigma classifier := by
  rw [← GaussianProjection.productBase_map_shift,Measure.map_map (by fun_prop) (by fun_prop)]
  have function : (observe center sigma classifier) ∘
      (fun x i => x i+normalized shift sigma i)=observe (fun i => center i+shift i) sigma classifier := by
    funext x
    have inner : affine center sigma (fun i => x i+normalized shift sigma i)=
        affine (fun i => center i+shift i) sigma x := by
      funext i
      dsimp only [affine,normalized]
      field_simp [positive.ne']; ring
    exact congrArg (fun v => classifier (GaussianVector.round v)) inner
  rw [function]
  rfl

/-- Exact all-classifier Gaussian smoothing bound in Euclidean distance.
Measurability follows from the actual finite Float classifier. Neither a
projection law nor a likelihood-ratio law is supplied as a hypothesis. -/
theorem lower_mass {n classes : Nat} (center shift : Fin n → ℝ) (sigma : ℝ) (positive : 0<sigma)
    (classifier : (Fin n → Float) → Fin classes) (label : Fin classes) (threshold : ℝ)
    (mass : GaussianCDF.cdf threshold≤(law center sigma classifier).real {label}) :
    GaussianCDF.cdf (threshold-GaussianProjection.length shift/sigma)≤
      (law (fun i => center i+shift i) sigma classifier).real {label} := by
  let event : Set (Fin n → ℝ) := (observe center sigma classifier) ⁻¹' {label}
  have measurable : MeasurableSet event := measurable_observe center sigma classifier (measurableSet_singleton label)
  have base_mass : GaussianCDF.cdf threshold≤(GaussianShift.productBase n).real event := by
    simpa only [law,map_measureReal_apply (measurable_observe center sigma classifier) (measurableSet_singleton label)] using mass
  have h := GaussianProjection.lower_event (normalized shift sigma) threshold event measurable base_mass
  rw [normalized_length shift sigma positive] at h
  rw [← map_measureReal_apply (measurable_observe center sigma classifier) (measurableSet_singleton label),
    shifted_law center shift sigma positive classifier] at h
  exact h

end Stochastic.GaussianSmoothing
