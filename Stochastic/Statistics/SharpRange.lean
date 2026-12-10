-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.Range

@[expose] public section

namespace Stochastic.Statistics

open MeasureTheory ProbabilityTheory

/-- A known absolute range gives the sharp variance proxy `R²`, without
computing a population mean, variance, or sampled variance at runtime. -/
theorem populationVariance_le_sq {m : Nat} (hm : 0 < m) (data : Fin m → ℝ)
    (R : ℝ) (hdata : ∀ i, |data i| ≤ R) : populationVariance data ≤ R^2 := by
  have hbounded : ∀ᵐ i ∂(uniformLaw m hm).toMeasure, data i ∈ Set.Icc (-R) R :=
    ae_of_all _ (fun i => abs_le.mp (hdata i))
  have h := variance_le_sub_mul_sub hbounded (Measurable.of_discrete).aemeasurable
  rw [uniform_variance hm, uniform_expectation hm] at h
  nlinarith [sq_nonneg (populationMean data)]

end Stochastic.Statistics
