-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace Stochastic.IntegralBounds

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}

theorem sqrt_memLp_two (hf : Integrable f P) (hpos : 0 ≤ᵐ[P] f) :
    MemLp (fun omega => Real.sqrt (f omega)) 2 P := by
  have hmeas := Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hmeas).mpr
  apply hf.congr
  filter_upwards [hpos] with omega h
  exact (Real.sq_sqrt h).symm

/-- Cauchy--Schwarz in a form that directly bounds a square-root envelope.
Only integrability of the nonnegative envelope is needed. -/
theorem sqrt_mean_le [IsProbabilityMeasure P] (hf : Integrable f P) (hpos : 0 ≤ᵐ[P] f)
    (B : ℝ) (hB : 0 ≤ B) (hbound : (∫ omega, f omega ∂P) ≤ B^2) :
    (∫ omega, Real.sqrt (f omega) ∂P) ≤ B := by
  have hvar := variance_nonneg (fun omega => Real.sqrt (f omega)) P
  rw [variance_eq_sub (sqrt_memLp_two hf hpos)] at hvar
  simp only [Pi.pow_def] at hvar
  have heq : (∫ omega, (Real.sqrt (f omega))^2 ∂P) = ∫ omega, f omega ∂P := by
    apply integral_congr_ae
    filter_upwards [hpos] with omega h
    exact Real.sq_sqrt h
  rw [heq] at hvar
  apply (sq_le_sq₀ (integral_nonneg (fun omega => Real.sqrt_nonneg (f omega))) hB).mp
  linarith

end Stochastic.IntegralBounds
