-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.MarkovStream
public import Stochastic.MCMC.CFTP.BitChoices
@[expose] public section
namespace Stochastic.AdaptiveCategorical
open MeasureTheory ProbabilityTheory
variable {S : Type} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] {M : Nat}

/-- A state-dependent exact mass and deterministic state update share the
cached DDG semantics, retaining divergence as an optional state. -/
noncomputable def output (mass : S → Speculative.Mass M) (update : S → Fin M → S) :
    Option S → (Nat → Bool) → Option S
  | none,_ => none
  | some state,bits => (CFTP.BitChoices.prepared (mass state)).outcome bits |>.map (update state)

noncomputable def suffix (mass : S → Speculative.Mass M) :
    Option S → (Nat → Bool) → (Nat → Bool)
  | none,bits => bits
  | some state,bits => (CFTP.BitChoices.prepared (mass state)).remainingStream bits

noncomputable def branches (mass : S → Speculative.Mass M) (update : S → Fin M → S) : Option S → PMF (Option S)
  | none => PMF.pure none
  | some state => ((mass state).pmf.map (update state)).map some

omit [Countable S] [MeasurableSingletonClass S] in
theorem measurable_output (mass : S → Speculative.Mass M) (update : S → Fin M → S) (state : Option S) :
    Measurable (output mass update state) := by
  cases state with
  | none => exact measurable_const
  | some state =>
    exact (measurable_of_countable (Option.map (update state))).comp
      (CFTP.BitChoices.prepared (mass state)).measurable_outcome

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem measurable_suffix (mass : S → Speculative.Mass M) (state : Option S) :
    Measurable (suffix mass state) := by
  cases state with
  | none => exact measurable_id
  | some state => exact (CFTP.BitChoices.prepared (mass state)).measurable_remainingStream

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
theorem suffix_law (mass : S → Speculative.Mass M) (state : Option S) :
    FairBitStream.measure.map (suffix mass state)=FairBitStream.measure := by
  cases state with
  | none => exact Measure.map_id
  | some state => exact (CFTP.BitChoices.prepared (mass state)).remaining_law_and_independence.1

omit [Countable S] [MeasurableSingletonClass S] in
theorem independent (mass : S → Speculative.Mass M) (update : S → Fin M → S) (state : Option S) :
    IndepFun (output mass update state) (suffix mass state) FairBitStream.measure := by
  cases state with
  | none => exact indepFun_const_left none id
  | some state =>
    exact (CFTP.BitChoices.outcome_remaining_independent (mass state)).comp
      (measurable_of_countable (Option.map (update state))) measurable_id

omit [Countable S] [MeasurableSingletonClass S] in
theorem output_law (mass : S → Speculative.Mass M) (update : S → Fin M → S) (state : Option S) :
    FairBitStream.measure.map (output mass update state)=(branches mass update state).toMeasure := by
  cases state with
  | none =>
    change FairBitStream.measure.map (fun _ : Nat → Bool => (none : Option S))=(PMF.pure none).toMeasure
    simp only [Measure.map_const,measure_univ,one_smul,PMF.toMeasure_pure]
  | some state =>
    change FairBitStream.measure.map (Option.map (update state) ∘ (CFTP.BitChoices.prepared (mass state)).outcome)=_
    rw [← Measure.map_map (measurable_of_countable _) (CFTP.BitChoices.prepared (mass state)).measurable_outcome,
      CFTP.BitChoices.prepared_outcome_law,
      PMF.toMeasure_map (Option.map (update state)) _ (measurable_of_countable _)]
    apply congrArg PMF.toMeasure
    change ((mass state).pmf.map some).map (Option.map (update state))=((mass state).pmf.map (update state)).map some
    rw [PMF.map_comp,PMF.map_comp]
    rfl

/-- The actual state-dependent DDG interpreter has the exact repeated-bind
law, starting from a deterministic state and an untouched fair stream. -/
theorem trajectory_law (mass : S → Speculative.Mass M) (update : S → Fin M → S) (initial : S) (n : Nat) :
    FairBitStream.measure.map (fun bits =>
      (AdaptiveMarkovStream.trajectory (fun _ => some initial) id (output mass update) (suffix mass) n bits).1)=
      (AdaptiveMarkovStream.stateLaw (PMF.pure (some initial)) (branches mass update) n).toMeasure := by
  exact AdaptiveMarkovStream.trajectory_law FairBitStream.measure (fun _ => some initial) id
    (output mass update) (suffix mass) measurable_const measurable_id
    (measurable_output mass update) (measurable_suffix mass) Measure.map_id
    (indepFun_const_left (some initial) id) (suffix_law mass) (independent mass update)
    (PMF.pure (some initial)) (branches mass update)
    (by simp only [Measure.map_const,measure_univ,one_smul,PMF.toMeasure_pure]) (output_law mass update) n

end Stochastic.AdaptiveCategorical
