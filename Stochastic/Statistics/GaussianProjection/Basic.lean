-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.GaussianShift.Threshold
@[expose] public section

namespace Stochastic.GaussianProjection
open MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators NNReal ENNReal

noncomputable def linear {n : Nat} (weights x : Fin n → ℝ) : ℝ := ∑ i, weights i*x i

noncomputable def energy {n : Nat} (weights : Fin n → ℝ) : ℝ := ∑ i, (weights i)^2

theorem energy_nonnegative {n : Nat} (weights : Fin n → ℝ) : 0≤energy weights :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Every linear projection of the actual finite product Gaussian has its
derived mean and variance. No projection law is postulated by the caller. -/
theorem linear_law {n : Nat} (weights : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 (1 : ℝ≥0))).map (linear weights)=
      gaussianReal 0 ⟨energy weights,energy_nonnegative weights⟩ := by
  let E := EuclideanSpace ℝ (Fin n)
  let form : StrongDual ℝ E := innerSL ℝ (toLp 2 weights)
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) form
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian] at h
  have norm : ‖form‖^2=energy weights := by
    rw [show form=innerSL ℝ (toLp 2 weights) from rfl,innerSL_apply_norm,
      EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [norm] at h
  have variance : (energy weights).toNNReal=⟨energy weights,energy_nonnegative weights⟩ := by
    exact Real.toNNReal_of_nonneg (energy_nonnegative weights)
  rw [variance] at h
  rw [← map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop)] at h
  have function : form ∘ (toLp 2)=linear weights := by
    funext x
    change inner ℝ (toLp 2 weights) (toLp 2 x)=linear weights x
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [linear,dotProduct,Pi.star_apply,star_trivial,mul_comm]

  rw [function] at h
  exact h

end Stochastic.GaussianProjection
