-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.InfiniteSum
@[expose] public section
namespace Stochastic.IntegrableSeries
open MeasureTheory Filter
open scoped Topology ENNReal
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (F : Nat → Ω → ℝ)

/-- Finite total expected absolute mass forces absolute convergence almost
everywhere; it is subsequently derived from the actual meeting tail. -/
theorem absolute_summable (measurable : ∀ n, AEStronglyMeasurable (F n) μ)
    (finite : (∑' n, ∫⁻ ω, ‖F n ω‖ₑ ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂μ, Summable (fun n => ‖F n ω‖) := by
  have mn : ∀ n, AEMeasurable (fun ω => ‖F n ω‖ₑ) μ := fun n => (measurable n).eNorm
  have h : (∫⁻ ω, ∑' n, ‖F n ω‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum mn]
    exact finite
  filter_upwards [ae_lt_top' (AEMeasurable.tsum mn) h] with ω hω
  exact tsum_eNorm_ne_top_iff_summable_norm.mp hω.ne

theorem stronglyMeasurable_sum (measurable : ∀ n, AEStronglyMeasurable (F n) μ)
    (finite : (∑' n, ∫⁻ ω, ‖F n ω‖ₑ ∂μ) ≠ ∞) :
    AEStronglyMeasurable (fun ω => ∑' n, F n ω) μ := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (Finset.range n).aestronglyMeasurable_fun_sum (fun i _ => measurable i))
  filter_upwards [absolute_summable μ F measurable finite] with ω hω
  exact hω.of_norm.tendsto_sum_tsum_nat

/-- A finite expected absolute series gives integrability of its full sum,
including both positive and negative correction terms. -/
theorem integrable_sum (measurable : ∀ n, AEStronglyMeasurable (F n) μ)
    (finite : (∑' n, ∫⁻ ω, ‖F n ω‖ₑ ∂μ) ≠ ∞) :
    Integrable (fun ω => ∑' n, F n ω) μ := by
  refine ⟨stronglyMeasurable_sum μ F measurable finite,?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  apply lt_of_le_of_lt (lintegral_mono (fun ω => eNorm_tsum_le_tsum_eNorm))
  rw [lintegral_tsum (fun n => (measurable n).eNorm)]
  exact finite.lt_top

/-- The integral of the complete correction sum equals the sum of the
integrals under the proved finite expected absolute mass condition. -/
theorem integral_sum (measurable : ∀ n, AEStronglyMeasurable (F n) μ)
    (finite : (∑' n, ∫⁻ ω, ‖F n ω‖ₑ ∂μ) ≠ ∞) :
    (∫ ω, ∑' n, F n ω ∂μ)=∑' n, ∫ ω, F n ω ∂μ :=
  MeasureTheory.integral_tsum measurable finite

end Stochastic.IntegrableSeries
