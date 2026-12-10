-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.OptionalPrefixCost
public import Stochastic.Randomness.FiniteIIDPast
@[expose] public section
namespace Stochastic.CFTP
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def bitInnovations {L : Nat} (mass : Speculative.Mass L) (n : Nat) (bits : Nat → Bool) :
    Option ((Fin L × Nat) × Nat) :=
  (BitChoices.prepared mass).streamExecution ((BitChoices.prepared mass).remainingStream^[n] bits)

def resultCost {L : Nat} : Option ((Fin L × Nat) × Nat) → ENNReal
  | none => ∞
  | some result => result.1.2

def resultSurvival {N L : Nat} (positive : 0<N) (images : Fin L → StateMap N) (n : Nat)
    (results : Fin n → Option ((Fin L × Nat) × Nat)) : ENNReal :=
  optionalSurvival positive images n (fun i => (results i).map (fun result => result.1.1))

noncomputable def stoppedBitCharge {N L : Nat} (positive : 0<N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (n : Nat) (bits : Nat → Bool) : ENNReal :=
  resultSurvival positive images n (FiniteIIDPast.past (bitInnovations mass) n bits)*resultCost (bitInnovations mass n bits)

noncomputable def stoppedBitCost {N L : Nat} (positive : 0<N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (bits : Nat → Bool) : ENNReal :=
  ∑' n, stoppedBitCharge positive mass images n bits

theorem measurable_bitInnovations {L : Nat} (mass : Speculative.Mass L) (n : Nat) :
    Measurable (bitInnovations mass n) :=
  (BitChoices.prepared mass).measurable_streamExecution.comp
    ((BitChoices.prepared mass).measurable_remainingStream.iterate n)

theorem bitInnovations_iid {L : Nat} (mass : Speculative.Mass L) :
    iIndepFun (bitInnovations mass) FairBitStream.measure :=
  Regeneration.infinite_iid FairBitStream.measure _ _
    (BitChoices.prepared mass).measurable_streamExecution (BitChoices.prepared mass).measurable_remainingStream
    (BitChoices.prepared mass).remaining_law_and_independence.1
    (BitChoices.prepared mass).remaining_law_and_independence.2

theorem resultSurvival_eq {N L : Nat} (positive : 0<N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (n : Nat) (bits : Nat → Bool) :
    resultSurvival positive images n (FiniteIIDPast.past (bitInnovations mass) n bits)=
      optionalSurvival positive images n (takeOptional n (BitChoices.observations mass bits)) := by
  apply congrArg (optionalSurvival positive images n)
  funext i
  exact (BitChoices.prepared mass).streamExecution_outcome _

theorem resultCost_expectation {L : Nat} (mass : Speculative.Mass L) (n : Nat) :
    (∫⁻ bits, resultCost (bitInnovations mass n bits) ∂FairBitStream.measure)=
      ∫⁻ bits, (BitChoices.prepared mass).streamCost bits ∂FairBitStream.measure := by
  change (∫⁻ bits, (BitChoices.prepared mass).streamCost
    ((BitChoices.prepared mass).remainingStream^[n] bits) ∂FairBitStream.measure)=_
  rw [← lintegral_map (BitChoices.prepared mass).measurable_streamCost
    ((BitChoices.prepared mass).measurable_remainingStream.iterate n),
    Regeneration.iterate_law FairBitStream.measure (BitChoices.prepared mass).remainingStream
      (BitChoices.prepared mass).measurable_remainingStream
      (BitChoices.prepared mass).remaining_law_and_independence.1 n]

theorem stoppedBitCharge_expectation {N L : Nat} (positive : 0<N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (n : Nat) :
    (∫⁻ bits, stoppedBitCharge positive mass images n bits ∂FairBitStream.measure)=
      outputLaw positive (mass.pmf.map images) n none*
        ∫⁻ bits, (BitChoices.prepared mass).streamCost bits ∂FairBitStream.measure := by
  unfold stoppedBitCharge
  rw [FiniteIIDPast.weighted_cost FairBitStream.measure (bitInnovations mass)
    (measurable_bitInnovations mass) (bitInnovations_iid mass) n (resultSurvival positive images n) resultCost
    (measurable_of_countable _) (measurable_of_countable _)]
  simp_rw [resultSurvival_eq]
  rw [optionalSurvival_expectation,resultCost_expectation]

theorem measurable_stoppedBitCharge {N L : Nat} (positive : 0<N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (n : Nat) : Measurable (stoppedBitCharge positive mass images n) :=
  ((measurable_of_countable (resultSurvival positive images n)).comp
    (FiniteIIDPast.measurable_past (bitInnovations mass) (measurable_bitInnovations mass) n)).mul
    ((measurable_of_countable resultCost).comp (measurable_bitInnovations mass n))

/-- Wald factorization is proved from the whole regenerative innovation
history. The stopping time is allowed to depend on previous sampled maps. -/
theorem stoppedBitCost_expectation {N L : Nat} (positive : 0<N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) :
    (∫⁻ bits, stoppedBitCost positive mass images bits ∂FairBitStream.measure)=
      (∑' n, outputLaw positive (mass.pmf.map images) n none)*
        ∫⁻ bits, (BitChoices.prepared mass).streamCost bits ∂FairBitStream.measure := by
  unfold stoppedBitCost
  rw [lintegral_tsum (fun n => (measurable_stoppedBitCharge positive mass images n).aemeasurable)]
  simp_rw [stoppedBitCharge_expectation]
  exact ENNReal.tsum_mul_right

theorem stoppedBitCost_geometric_bound {N L : Nat} (positive : 0<N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) :
    (∫⁻ bits, stoppedBitCost positive mass images bits ∂FairBitStream.measure)≤
      (1-noncoalescence positive (mass.pmf.map images))⁻¹*
        ∫⁻ bits, (BitChoices.prepared mass).streamCost bits ∂FairBitStream.measure := by
  rw [stoppedBitCost_expectation]
  have tail : (∑' n, outputLaw positive (mass.pmf.map images) n none)≤
      (1-noncoalescence positive (mass.pmf.map images))⁻¹ := by
    rw [← ENNReal.tsum_geometric]
    exact tsum_le_tsum (fun n => output_failure_geometric positive (mass.pmf.map images) n)
  exact mul_le_mul_of_nonneg_right tail zero_le

end Stochastic.CFTP
