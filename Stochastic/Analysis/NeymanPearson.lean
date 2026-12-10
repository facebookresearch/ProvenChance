-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Stochastic.Sampling.GaussianCDF
@[expose] public section

namespace Stochastic.NeymanPearson
open MeasureTheory Set

/-- Among measurable events with at least the mass of a lower likelihood-ratio
threshold, that threshold minimizes the alternative probability. The proof
uses the entire event, rather than a pointwise classifier margin. -/
theorem lower_likelihood_threshold {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (density : Ω → ℝ) (integrable : Integrable density μ)
    (threshold : ℝ) (nonnegative : 0 ≤ threshold) (event region : Set Ω)
    (event_measurable : MeasurableSet event) (region_measurable : MeasurableSet region)
    (inside : ∀ x∈region, density x ≤ threshold)
    (outside : ∀ x∉region, threshold ≤ density x)
    (mass : μ.real region ≤ μ.real event) :
    (∫ x in region, density x ∂μ) ≤ ∫ x in event, density x ∂μ := by
  have ones : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have event_one := ones.indicator event_measurable
  have region_one := ones.indicator region_measurable
  have event_density := integrable.indicator event_measurable
  have region_density := integrable.indicator region_measurable
  have pointwise : ∀ x : Ω,
      threshold*(event.indicator (fun _ => (1:ℝ)) x-region.indicator (fun _ => (1:ℝ)) x) ≤
        event.indicator density x-region.indicator density x := by
    intro x
    by_cases he : x∈event <;> by_cases hr : x∈region
    · simp only [indicator_of_mem he,indicator_of_mem hr,sub_self,mul_zero,le_refl]
    · simp only [indicator_of_mem he,indicator_of_notMem hr,sub_zero,mul_one]
      exact outside x hr
    · simp only [indicator_of_notMem he,indicator_of_mem hr,zero_sub,mul_neg,mul_one]
      exact neg_le_neg (inside x hr)
    · simp only [indicator_of_notMem he,indicator_of_notMem hr,sub_self,mul_zero,le_refl]
  have bound := integral_mono ((event_one.sub region_one).const_mul threshold)
    (event_density.sub region_density) pointwise
  rw [integral_const_mul] at bound
  simp only [Pi.sub_apply] at bound
  rw [integral_sub event_one region_one,
    integral_sub event_density region_density,
    integral_indicator event_measurable,integral_indicator region_measurable,
    integral_indicator event_measurable,integral_indicator region_measurable,
    integral_const,integral_const] at bound
  simp only [smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ] at bound
  have positive := mul_nonneg nonnegative (sub_nonneg.mpr mass)
  simp only [measureReal_def] at positive
  linarith

end Stochastic.NeymanPearson
