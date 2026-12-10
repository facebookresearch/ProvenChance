-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.StoppingBridge
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory
open MeasureTheory

/-- The mathematical observable reads the estimate returned by the same
unbounded generic sampler; null divergence remains visible in its Option. -/
noncomputable def executedOutput {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) :
    Option ((ℚ × Nat) × Nat) := plan.sample (BitProgram.streamBit bits) 0

noncomputable def executedEstimate {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) : ℝ :=
  match executedOutput plan bits with
  | none => 0
  | some result => result.1.1

/-- Preparation proves almost-sure termination of the actual unbounded
DDG sampler and meeting loop, rather than assuming successful execution. -/
theorem executedOutput_almost_sure {N : Nat} (plan : UnbiasedPlan N) :
    ∀ᵐ bits ∂FairBitStream.measure, (executedOutput plan bits).isSome := by
  filter_upwards [meeting_almost_sure plan,meeting_persists plan] with bits meeting faithful
  obtain ⟨n,output,_⟩ := sample_of_meeting plan bits faithful meeting
  change (plan.sample (BitProgram.streamBit bits) 0).isSome
  rw [output]
  rfl

/-- The execution bridge identifies the running estimator with the complete
integrable correction series almost everywhere. -/
theorem executedEstimate_eq {N : Nat} (plan : UnbiasedPlan N) :
    executedEstimate plan=ᵐ[FairBitStream.measure] estimate plan := by
  filter_upwards [meeting_almost_sure plan,meeting_persists plan] with bits meeting faithful
  obtain ⟨n,output,value⟩ := sample_of_meeting plan bits faithful meeting
  change (match plan.sample (BitProgram.streamBit bits) 0 with
    | none => (0 : ℝ)
    | some result => (result.1.1 : ℝ))=estimate plan bits
  rw [output]
  exact value.symm

/-- The returned exact rational estimator is integrable for every prepared
plan; no moment or meeting-tail premise is required from a user. -/
theorem executedEstimate_integrable {N : Nat} (plan : UnbiasedPlan N) :
    Integrable (executedEstimate plan) FairBitStream.measure :=
  (estimate_integrable plan).congr (executedEstimate_eq plan).symm

/-- The estimator returned by the actual cached DDG/unbounded loop has the
exact admitted stationary mean, with integrability and termination proved. -/
theorem executedEstimate_unbiased {N : Nat} (plan : UnbiasedPlan N) :
    (∫ bits,executedEstimate plan bits ∂FairBitStream.measure)=
      (finiteExpectation plan.stationary.target (fun a : Fin N => plan.reward[a.val]) : ℝ) := by
  rw [integral_congr_ae (executedEstimate_eq plan)]
  exact estimate_unbiased plan

end Stochastic.FiniteCoupling.LaggedTrajectory
