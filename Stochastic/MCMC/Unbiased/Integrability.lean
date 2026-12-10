-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.Trajectory
public import Stochastic.Analysis.IntegrableSeries
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory
open MeasureTheory
open scoped ENNReal

/-- Every coefficient is computed from the admitted finite initial law,
transition matrix, metric and reward vector. -/
def correctionCoefficient {N : Nat} (plan : UnbiasedPlan N) : ℚ :=
  2*rewardEnvelope (fun a : Fin N => plan.reward[a.val])*
    (productJoint (push plan.initial plan.stationary.chain.rows) plan.initial).cost plan.stationary.chain.metric.distance

theorem correctionCoefficient_nonnegative {N : Nat} (plan : UnbiasedPlan N) : 0 ≤ correctionCoefficient plan :=
  mul_nonneg (mul_nonneg (by norm_num) (rewardEnvelope_nonnegative _))
    (Joint.cost_nonnegative _ plan.stationary.chain.metric.distance plan.stationary.chain.metric.nonnegative)

theorem correction_norm_bound {N : Nat} (plan : UnbiasedPlan N) (n : Nat) :
    (∫⁻ bits, ‖correction plan n bits‖ₑ ∂FairBitStream.measure) ≤
      ENNReal.ofReal (correctionCoefficient plan : ℝ)*ENNReal.ofReal (plan.stationary.chain.rate : ℝ)^n := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_correction plan n)]
  have hr : (0 : ℝ) ≤ plan.stationary.chain.rate := by exact_mod_cast plan.stationary.chain.rate_nonnegative
  have hc : (0 : ℝ) ≤ correctionCoefficient plan := by exact_mod_cast correctionCoefficient_nonnegative plan
  have bound : (∫ bits, ‖correction plan n bits‖ ∂FairBitStream.measure) ≤
      (correctionCoefficient plan : ℝ)*(plan.stationary.chain.rate : ℝ)^n := by
    convert correction_absolute_bound plan n using 1
    unfold correctionCoefficient
    push_cast
    ring
  have h := ENNReal.ofReal_le_ofReal bound
  rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_pow hr n] at h
  exact h

/-- The full expected absolute correction mass has a finite geometric bound,
so integrability is proved for every prepared plan. -/
theorem expected_absolute_sum_bound {N : Nat} (plan : UnbiasedPlan N) :
    (∑' n, ∫⁻ bits, ‖correction plan n bits‖ₑ ∂FairBitStream.measure) ≤
      ENNReal.ofReal (correctionCoefficient plan : ℝ)*
        (1-ENNReal.ofReal (plan.stationary.chain.rate : ℝ))⁻¹ := by
  calc
    _ ≤ ∑' n, ENNReal.ofReal (correctionCoefficient plan : ℝ)*
        ENNReal.ofReal (plan.stationary.chain.rate : ℝ)^n := tsum_le_tsum (correction_norm_bound plan)
    _ = _ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

theorem expected_absolute_sum_finite {N : Nat} (plan : UnbiasedPlan N) :
    (∑' n, ∫⁻ bits, ‖correction plan n bits‖ₑ ∂FairBitStream.measure) ≠ ∞ := by
  have hr : ENNReal.ofReal (plan.stationary.chain.rate : ℝ) < 1 :=
    ENNReal.ofReal_lt_one.mpr (by exact_mod_cast plan.stationary.chain.rate_contracting)
  apply ne_of_lt
  apply lt_of_le_of_lt (expected_absolute_sum_bound plan)
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr)

noncomputable def correctionSum {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) : ℝ :=
  ∑' n, correction plan n bits

theorem correctionSum_integrable {N : Nat} (plan : UnbiasedPlan N) :
    Integrable (correctionSum plan) FairBitStream.measure :=
  IntegrableSeries.integrable_sum FairBitStream.measure (correction plan)
    (fun n => (measurable_correction plan n).aestronglyMeasurable) (expected_absolute_sum_finite plan)

theorem correctionSum_integral {N : Nat} (plan : UnbiasedPlan N) :
    (∫ bits, correctionSum plan bits ∂FairBitStream.measure)=
      ∑' n, ((laggedJoint plan.stationary.chain plan.initial n).expectedDifference
        (fun a : Fin N => plan.reward[a.val]) : ℝ) := by
  change (∫ bits, ∑' n, correction plan n bits ∂FairBitStream.measure)=_
  rw [IntegrableSeries.integral_sum FairBitStream.measure (correction plan)
    (fun n => (measurable_correction plan n).aestronglyMeasurable) (expected_absolute_sum_finite plan)]
  simp_rw [correction_expectation]

end Stochastic.FiniteCoupling.LaggedTrajectory
