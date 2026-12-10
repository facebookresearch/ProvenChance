-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Regeneration
public import Stochastic.Sampling.CategoricalFullSemantics
@[expose] public section

/-! Full joint categorical batch laws, with finite expected bit cost and divergence retained. -/

namespace Stochastic.CategoricalDigits
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem Weights.measurable_remainingStream {M : Nat} (data : Weights M) : Measurable data.remainingStream := by
  intro B hB
  have he : data.remainingStream ⁻¹' B=⋃ value : Option ((Fin M × Nat) × Nat),
      {bits | data.streamExecution bits=value} ∩ (FairBitStream.suffix (executionCost value) ⁻¹' B) := by
    ext bits
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    constructor
    · intro hb
      exact ⟨data.streamExecution bits,rfl,hb⟩
    · rintro ⟨value,hvalue,hb⟩
      change FairBitStream.suffix (executionCost (data.streamExecution bits)) bits ∈ B
      rw [hvalue]
      exact hb
  rw [he]
  exact MeasurableSet.iUnion (fun value =>
    ((measurableSet_singleton value).preimage data.measurable_streamExecution).inter
      (hB.preimage (FairBitStream.measurable_suffix (executionCost value))))

open MeasureTheory
open scoped BigOperators ENNReal

theorem Weights.measurable_streamCost {M : Nat} (data : Weights M) : Measurable data.streamCost := by
  let f : Option ((Fin M × Nat) × Nat) → ENNReal := fun result =>
    match result with
    | none => ∞
    | some value => value.1.2
  exact (measurable_of_countable f).comp data.measurable_streamExecution

noncomputable def Weights.batchCost {M : Nat} (data : Weights M) (n : Nat) (bits : Nat → Bool) : ENNReal :=
  Regeneration.totalCost data.remainingStream data.streamCost n bits

theorem Weights.batchCost_expectation {M : Nat} (data : Weights M) (n : Nat) :
    (∫⁻ bits, data.batchCost n bits ∂FairBitStream.measure)=
      (n : ENNReal)*(∫⁻ bits, data.streamCost bits ∂FairBitStream.measure) := by
  unfold Weights.batchCost
  exact Regeneration.totalCost_expectation FairBitStream.measure data.remainingStream
    data.measurable_remainingStream data.remaining_law_and_independence.1
    data.streamCost data.measurable_streamCost n

theorem Weights.streamCost_finite_expectation {M : Nat} (data : Weights M) :
    (∫⁻ bits, data.streamCost bits ∂FairBitStream.measure) < ∞ := by
  rw [data.streamCost_eq_queryCost]
  unfold Weights.queryCost
  split_ifs with h
  · exact (data.table h).queryCost_finite_expectation
  · simp only [lintegral_zero]
    exact ENNReal.zero_lt_top

theorem Weights.batchCost_finite_expectation {M : Nat} (data : Weights M) (n : Nat) :
    (∫⁻ bits, data.batchCost n bits ∂FairBitStream.measure) < ∞ := by
  rw [data.batchCost_expectation]
  exact ENNReal.mul_lt_top (by simp) data.streamCost_finite_expectation

theorem Weights.batchCost_entropy_window {M : Nat} (data : Weights M) (n : Nat) (hn : 0 < n) :
    (n : ℝ)*data.entropy ≤ (∫⁻ bits, data.batchCost n bits ∂FairBitStream.measure).toReal ∧
      (∫⁻ bits, data.batchCost n bits ∂FairBitStream.measure).toReal < (n : ℝ)*(data.entropy+2) := by
  rw [data.batchCost_expectation,ENNReal.toReal_mul]
  have h := data.stream_cost_entropy_window
  have positive : (0 : ℝ) < n := by exact_mod_cast hn
  simpa only [ENNReal.toReal_natCast] using
    And.intro (mul_le_mul_of_nonneg_left h.1 positive.le) (mul_lt_mul_of_pos_left h.2 positive)

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal


def Weights.batchResults {M : Nat} (data : Weights M) (n : Nat) (bits : Nat → Bool) :
    Fin n → Option ((Fin M × Nat) × Nat) :=
  Regeneration.observations data.streamExecution data.remainingStream n bits

theorem Weights.batchResults_iid {M : Nat} (data : Weights M) (n : Nat) :
    iIndepFun (fun i : Fin n => fun bits => data.batchResults n bits i) FairBitStream.measure :=
  Regeneration.finite_iid FairBitStream.measure data.streamExecution data.remainingStream
    data.measurable_streamExecution data.measurable_remainingStream
    data.remaining_law_and_independence.1 data.remaining_law_and_independence.2 n

theorem Weights.batchResults_joint_law {M : Nat} (data : Weights M) (n : Nat) :
    FairBitStream.measure.map (data.batchResults n)=
      Measure.pi (fun _ : Fin n => FairBitStream.measure.map data.streamExecution) :=
  Regeneration.finite_joint_law FairBitStream.measure data.streamExecution data.remainingStream
    data.measurable_streamExecution data.measurable_remainingStream
    data.remaining_law_and_independence.1 data.remaining_law_and_independence.2 n

theorem Weights.batch_categories_exact {M : Nat} (data : Weights M) (n : Nat) (values : Fin n → Fin M) :
    FairBitStream.measure {bits | ∀ i, (data.batchResults n bits i).map (fun result => result.1.1)=some (values i)}=
      ∏ i, ENNReal.ofReal (data.probability (values i)) := by
  let B (i : Fin n) : Set (Option ((Fin M × Nat) × Nat)) :=
    {result | result.map (fun value => value.1.1)=some (values i)}
  have hB : ∀ i, MeasurableSet (B i) := fun i => (Set.to_countable _).measurableSet
  have h := Regeneration.joint_event FairBitStream.measure data.streamExecution data.remainingStream
    data.measurable_streamExecution data.measurable_remainingStream
    data.remaining_law_and_independence.1 data.remaining_law_and_independence.2 n B hB
  refine h.trans ?_
  apply Finset.prod_congr rfl
  intro i _
  change FairBitStream.measure {bits | (data.streamExecution bits).map (fun result => result.1.1)=some (values i)}=_
  simp_rw [data.streamExecution_outcome]
  exact data.outcome_some_measure (values i)

theorem Weights.streamExecution_none_null {M : Nat} (data : Weights M) :
    FairBitStream.measure {bits | data.streamExecution bits=none}=0 := by
  have he : {bits | data.streamExecution bits=none}={bits | data.outcome bits=none} := by
    ext bits
    change data.streamExecution bits=none ↔ data.outcome bits=none
    rw [← data.streamExecution_outcome,Option.map_eq_none_iff]
  rw [he]
  exact data.almost_sure_termination

theorem Weights.batch_no_divergence {M : Nat} (data : Weights M) (n : Nat) :
    FairBitStream.measure {bits | ∃ i, data.batchResults n bits i=none}=0 := by
  have he : {bits | ∃ i, data.batchResults n bits i=none}=
      ⋃ i : Fin n, {bits | data.batchResults n bits i=none} := by
    ext bits
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
  rw [he]
  apply measure_iUnion_null_iff.mpr
  intro i
  have h := Regeneration.coordinate_law FairBitStream.measure data.streamExecution data.remainingStream
    data.measurable_streamExecution data.measurable_remainingStream
    data.remaining_law_and_independence.1 i.val
  exact ((Measure.map_apply
    (data.measurable_streamExecution.comp (data.measurable_remainingStream.iterate i.val))
    (measurableSet_singleton none)).symm.trans
    ((congrArg (fun μ : Measure (Option ((Fin M × Nat) × Nat)) => μ {none}) h).trans
      (Measure.map_apply data.measurable_streamExecution (measurableSet_singleton none)))).trans
    data.streamExecution_none_null

end Stochastic.CategoricalDigits
