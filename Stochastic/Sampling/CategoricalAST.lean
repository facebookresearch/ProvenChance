-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalLimit

@[expose] public section
namespace Stochastic.CategoricalDigits
open Filter MeasureTheory
open scoped Topology BigOperators

theorem Table.measurable_prefixRun {M : Nat} (table : Table M) (fuel : Nat) :
    Measurable (table.prefixRun fuel) :=
  FairBitStream.measurable_run (table.sampler fuel)

theorem Table.prefix_atom {M : Nat} (table : Table M) (fuel : Nat) (value : Option (Fin M)) :
    FairBitStream.measure {bits | (table.prefixRun fuel bits).1 = value} =
      (BitProgram.program (table.sampler fuel)).law value := by
  have h := congrArg (fun measure : Measure (Option (Fin M)) => measure {value})
    (FairBitStream.value_law (table.sampler fuel))
  change (FairBitStream.measure.map (fun bits => (table.prefixRun fuel bits).1)) {value} =
    (BitProgram.program (table.sampler fuel)).law.toMeasure {value} at h
  rw [Measure.map_apply (table.measurable_prefixRun fuel).fst (measurableSet_singleton value),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton value)] at h
  exact h

theorem Table.measurableSet_prefix_atom {M : Nat} (table : Table M) (fuel : Nat)
    (value : Option (Fin M)) : MeasurableSet {bits | (table.prefixRun fuel bits).1 = value} :=
  (measurableSet_singleton value).preimage (table.measurable_prefixRun fuel).fst

theorem Table.outcome_some_set {M : Nat} (table : Table M) (i : Fin M) :
    {bits | table.outcome bits = some i} = ⋃ fuel, {bits | (table.prefixRun fuel bits).1 = some i} := by
  ext bits
  simp only [Set.mem_ofPred_eq,Set.mem_iUnion,table.outcome_some_iff]

theorem Table.outcome_none_set {M : Nat} (table : Table M) :
    {bits | table.outcome bits = none} = ⋂ fuel, {bits | (table.prefixRun fuel bits).1 = none} := by
  ext bits
  simp only [Set.mem_ofPred_eq,Set.mem_iInter,table.outcome_none_iff]

theorem Table.measurable_outcome {M : Nat} (table : Table M) : Measurable table.outcome := by
  have hm : ∀ value : Option (Fin M), MeasurableSet {bits | table.outcome bits = value} := by
    intro value
    cases value with
    | none =>
      rw [table.outcome_none_set]
      exact MeasurableSet.iInter (fun fuel => table.measurableSet_prefix_atom fuel none)
    | some i =>
      rw [table.outcome_some_set]
      exact MeasurableSet.iUnion (fun fuel => table.measurableSet_prefix_atom fuel (some i))
  intro s _
  have he : table.outcome ⁻¹' s = ⋃ value ∈ s, {bits | table.outcome bits = value} := by
    ext bits
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨table.outcome bits,h,rfl⟩
    · rintro ⟨value,h,hv⟩
      exact hv.symm ▸ h
  rw [he]
  exact MeasurableSet.iUnion (fun value => MeasurableSet.iUnion (fun _ => hm value))

theorem Table.acceptance_monotone {M : Nat} (table : Table M) (i : Fin M) :
    Monotone (fun fuel => {bits | (table.prefixRun fuel bits).1 = some i}) := by
  intro n m hnm bits hb
  change (table.prefixRun m bits).1 = some i
  rw [table.prefixRun_refines_le hnm bits (by rw [hb]; exact Option.some_ne_none i)]
  exact hb

theorem Table.failure_antitone {M : Nat} (table : Table M) :
    Antitone (fun fuel => {bits | (table.prefixRun fuel bits).1 = none}) := by
  intro n m hnm bits hb
  change (table.prefixRun n bits).1 = none
  by_contra hn
  change (table.prefixRun m bits).1 = none at hb
  rw [table.prefixRun_refines_le hnm bits hn] at hb
  exact hn hb

theorem Table.outcome_some_measure {M : Nat} (table : Table M) (i : Fin M) :
    FairBitStream.measure {bits | table.outcome bits = some i} =
      ENNReal.ofReal ((table.weights i : ℝ)/(table.denominator : ℝ)) := by
  rw [table.outcome_some_set]
  have ht := tendsto_measure_iUnion_atTop (μ := FairBitStream.measure) (table.acceptance_monotone i)
  have hl := ENNReal.tendsto_ofReal (table.accepted_tendsto i)
  have he : (fun fuel => ENNReal.ofReal
      (((BitProgram.program (table.sampler fuel)).law (some i)).toReal)) =
      (fun fuel => FairBitStream.measure {bits | (table.prefixRun fuel bits).1 = some i}) := by
    funext fuel
    rw [table.prefix_atom,ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [he] at hl
  exact tendsto_nhds_unique ht hl

/-- The executable prefix family terminates almost surely on the constructed
fresh fair-bit stream; no claim is made for deterministic or finite-key sources. -/
theorem Table.almost_sure_termination {M : Nat} (table : Table M) :
    FairBitStream.measure {bits | table.outcome bits = none} = 0 := by
  rw [table.outcome_none_set]
  have ht := tendsto_measure_iInter_atTop (μ := FairBitStream.measure)
    (fun fuel => (table.measurableSet_prefix_atom fuel none).nullMeasurableSet)
    table.failure_antitone ⟨0,measure_ne_top _ _⟩
  have hl := ENNReal.tendsto_ofReal table.failure_tendsto
  have he : (fun fuel => ENNReal.ofReal
      (((BitProgram.program (table.sampler fuel)).law none).toReal)) =
      (fun fuel => FairBitStream.measure {bits | (table.prefixRun fuel bits).1 = none}) := by
    funext fuel
    rw [table.prefix_atom,ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [he,ENNReal.ofReal_zero] at hl
  exact tendsto_nhds_unique ht hl

end Stochastic.CategoricalDigits
