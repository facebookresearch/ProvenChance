-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.Integrability
public import Stochastic.MCMC.Unbiased.InitialReward
public import Stochastic.MCMC.PathCoupling.ExpectationLimit
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory
open MeasureTheory Filter
open scoped ENNReal Topology

/-- The unbounded lagged-chain estimator is a genuine integrable correction
series on the actual adaptive DDG trajectory initialized by three draws. -/
noncomputable def estimate {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) : ℝ :=
  initialReward plan bits+correctionSum plan bits

theorem estimate_integrable {N : Nat} (plan : UnbiasedPlan N) :
    Integrable (estimate plan) FairBitStream.measure :=
  (initialReward_integrable plan).add (correctionSum_integrable plan)

theorem correction_integrals_summable {N : Nat} (plan : UnbiasedPlan N) :
    Summable (fun n => ∫ bits, correction plan n bits ∂FairBitStream.measure) := by
  apply Summable.of_eNorm
  apply ne_of_lt
  exact (tsum_le_tsum (fun n => eNorm_integral_le_lintegral_eNorm (correction plan n))).trans_lt
    (expected_absolute_sum_finite plan).lt_top

theorem estimate_integral_series {N : Nat} (plan : UnbiasedPlan N) :
    (∫ bits, estimate plan bits ∂FairBitStream.measure)=
      (∫ bits, initialReward plan bits ∂FairBitStream.measure)+
        ∑' n, ∫ bits, correction plan n bits ∂FairBitStream.measure := by
  change (∫ bits, initialReward plan bits+correctionSum plan bits ∂FairBitStream.measure)=_
  rw [integral_add (initialReward_integrable plan) (correctionSum_integrable plan)]
  rw [correctionSum_integral]
  simp_rw [correction_expectation]

/-- Every finite expected truncation telescopes using the actual pair
marginals; the trajectories are allowed to be dependent. -/
theorem finite_estimate_expectation {N : Nat} (plan : UnbiasedPlan N) (n : Nat) :
    (∫ bits, initialReward plan bits ∂FairBitStream.measure)+
      ∑ i ∈ Finset.range n, ∫ bits, correction plan i bits ∂FairBitStream.measure=
      (finiteExpectation (iterate plan.stationary.chain.rows n plan.initial)
        (fun a : Fin N => plan.reward[a.val]) : ℝ) := by
  rw [initialReward_expectation]
  simp_rw [correction_expectation]
  exact_mod_cast lagged_telescope plan.stationary.chain plan.initial (fun a : Fin N => plan.reward[a.val]) n

/-- The full adaptive DDG lagged-chain estimator has the exact stationary
mean. Integrability and convergence follow from preparation and are proved,
not supplied as statistical hypotheses. -/
theorem estimate_unbiased {N : Nat} (plan : UnbiasedPlan N) :
    (∫ bits, estimate plan bits ∂FairBitStream.measure)=
      (finiteExpectation plan.stationary.target (fun a : Fin N => plan.reward[a.val]) : ℝ) := by
  have h : Tendsto (fun n => (∫ bits, initialReward plan bits ∂FairBitStream.measure)+
      ∑ i ∈ Finset.range n, ∫ bits, correction plan i bits ∂FairBitStream.measure) atTop
      (𝓝 (∫ bits, estimate plan bits ∂FairBitStream.measure)) := by
    rw [estimate_integral_series]
    exact tendsto_const_nhds.add (correction_integrals_summable plan).tendsto_sum_tsum_nat
  simp_rw [finite_estimate_expectation] at h
  exact tendsto_nhds_unique h
    (plan.stationary.expectation_tendsto plan.initial (fun a : Fin N => plan.reward[a.val]))

end Stochastic.FiniteCoupling.LaggedTrajectory
