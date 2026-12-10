-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.RegenerationInfinite
public import Stochastic.MCMC.CFTP.StationaryKernel
public import Stochastic.Sampling.CategoricalBatchExecution
@[expose] public section
namespace Stochastic.CFTP.BitChoices
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def prepared {L : Nat} (mass : Speculative.Mass L) : CategoricalDigits.Weights L :=
  mass.rationalWeights.cachedNormalized

/-- Regeneration retains categorical divergence explicitly as `none`. -/
noncomputable def observations {L : Nat} (mass : Speculative.Mass L) (bits : Nat → Bool) : Nat → Option (Fin L) :=
  Regeneration.infiniteObservations (prepared mass).outcome (prepared mass).remainingStream bits

theorem prepared_probability {L : Nat} (mass : Speculative.Mass L) (i : Fin L) :
    (prepared mass).probability i=(mass.values[i.val] : ℝ) := by
  unfold prepared
  rw [CategoricalDigits.RationalWeights.cachedNormalized_correct]
  unfold CategoricalDigits.Weights.probability
  have h := congrArg (fun q : ℚ => (q : ℝ)) (mass.rationalWeights.normalized_probability i)
  simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_sum,Speculative.Mass.rationalWeights,
    mass.normalized,div_one] using h

theorem prepared_outcome_law {L : Nat} (mass : Speculative.Mass L) :
    FairBitStream.measure.map (prepared mass).outcome=(mass.pmf.map some).toMeasure := by
  apply Measure.ext_of_singleton
  intro value
  rw [Measure.map_apply (prepared mass).measurable_outcome (measurableSet_singleton value),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton value)]
  cases value with
  | none =>
    change FairBitStream.measure {bits | (prepared mass).outcome bits=none}=(mass.pmf.map some) none
    rw [(prepared mass).almost_sure_termination]
    simp [PMF.map_apply]
  | some i =>
    change FairBitStream.measure {bits | (prepared mass).outcome bits=some i}=(mass.pmf.map some) (some i)
    rw [(prepared mass).outcome_some_measure,prepared_probability]
    simp [PMF.map_apply,Option.some.injEq,tsum_fintype,Speculative.Mass.pmf_apply]

theorem outcome_remaining_independent {L : Nat} (mass : Speculative.Mass L) :
    IndepFun (prepared mass).outcome (prepared mass).remainingStream FairBitStream.measure := by
  let category : Option ((Fin L × Nat) × Nat) → Option (Fin L) := fun value => value.map (fun result => result.1.1)
  have he : category ∘ (prepared mass).streamExecution=(prepared mass).outcome :=
    funext (prepared mass).streamExecution_outcome
  have h := (prepared mass).remaining_law_and_independence.2.comp
    (measurable_of_countable category) measurable_id
  simpa only [he,Function.id_comp] using h

theorem measurable_observations {L : Nat} (mass : Speculative.Mass L) : Measurable (observations mass) :=
  Regeneration.measurable_infiniteObservations _ _ (prepared mass).measurable_outcome
    (prepared mass).measurable_remainingStream

/-- The actual cached DDG stream produces the complete countable categorical
product law, including its zero-probability divergence values. -/
theorem observations_law {L : Nat} (mass : Speculative.Mass L) :
    FairBitStream.measure.map (observations mass)=
      Measure.infinitePi (fun _ : Nat => (mass.pmf.map some).toMeasure) := by
  unfold observations
  rw [Regeneration.infinite_joint_law FairBitStream.measure _ _
    (prepared mass).measurable_outcome (prepared mass).measurable_remainingStream
    (prepared mass).remaining_law_and_independence.1 (outcome_remaining_independent mass),
    prepared_outcome_law]

/-- No artificial category is assigned when an individual DDG run diverges. -/
theorem all_observations_terminate {L : Nat} (mass : Speculative.Mass L) :
    ∀ᵐ bits ∂FairBitStream.measure, ∀ n, observations mass bits n ≠ none := by
  rw [ae_all_iff]
  intro n
  have law := Regeneration.coordinate_law FairBitStream.measure (prepared mass).outcome
    (prepared mass).remainingStream (prepared mass).measurable_outcome
    (prepared mass).measurable_remainingStream (prepared mass).remaining_law_and_independence.1 n
  rw [ae_iff]
  change FairBitStream.measure {bits | ¬observations mass bits n ≠ none}=0
  simp only [not_not]
  change FairBitStream.measure ((fun bits => (prepared mass).outcome ((prepared mass).remainingStream^[n] bits)) ⁻¹' {none})=0
  exact (Measure.map_apply ((prepared mass).measurable_outcome.comp
    ((prepared mass).measurable_remainingStream.iterate n)) (measurableSet_singleton none)).symm.trans
    ((congrArg (fun ν : Measure (Option (Fin L)) => ν {none}) law).trans
    ((Measure.map_apply (prepared mass).measurable_outcome (measurableSet_singleton none)).trans
    (prepared mass).almost_sure_termination))

end Stochastic.CFTP.BitChoices
