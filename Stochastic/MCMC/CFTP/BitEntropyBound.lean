-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.UnboundedBitCost
@[expose] public section
namespace Stochastic.CFTP
open MeasureTheory
open scoped ENNReal

/-- An entropy-sensitive bound for the actual unbounded cached DDG CFTP
runner. Its checked one-step failure mass is strictly below one. -/
theorem Plan.executedUnboundedBitCost_entropy_bound {N L : Nat} (plan : Plan N L) :
    (∫⁻ bits, executedUnboundedBitCost plan.positive plan.kernel.choices plan.kernel.image bits
      ∂FairBitStream.measure).toReal<
      ((BitChoices.prepared plan.kernel.choices).entropy+2)/(1-(plan.kernel.failureMass plan.positive : ℝ)) := by
  have nonnegative : 0≤(plan.kernel.failureMass plan.positive : ℝ) := by
    exact_mod_cast plan.kernel.failureMass_nonnegative plan.positive
  have contracting : (plan.kernel.failureMass plan.positive : ℝ)<1 := by exact_mod_cast plan.coalescence
  have positive : 0<1-(plan.kernel.failureMass plan.positive : ℝ) := sub_pos.mpr contracting
  have coefficient : (1-noncoalescence plan.positive plan.kernel.mapPMF)⁻¹=
      ENNReal.ofReal ((1-(plan.kernel.failureMass plan.positive : ℝ))⁻¹) := by
    rw [plan.kernel.noncoalescence_exact,← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 nonnegative,
      ← ENNReal.ofReal_inv_of_pos positive]
  have bound := plan.executedUnboundedBitCost_bound
  rw [coefficient] at bound
  have finite : ENNReal.ofReal ((1-(plan.kernel.failureMass plan.positive : ℝ))⁻¹)*
      (∫⁻ bits, (BitChoices.prepared plan.kernel.choices).streamCost bits ∂FairBitStream.measure)≠∞ :=
    (ENNReal.mul_lt_top (by simp) (BitChoices.prepared plan.kernel.choices).streamCost_finite_expectation).ne
  have realBound := ENNReal.toReal_mono finite bound
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr positive.le)] at realBound
  calc
    _ ≤ _ := realBound
    _ < (1-(plan.kernel.failureMass plan.positive : ℝ))⁻¹*((BitChoices.prepared plan.kernel.choices).entropy+2) :=
      mul_lt_mul_of_pos_left (BitChoices.prepared plan.kernel.choices).stream_cost_entropy_window.2 (inv_pos.mpr positive)
    _ = _ := by rw [div_eq_mul_inv]; ring

end Stochastic.CFTP
