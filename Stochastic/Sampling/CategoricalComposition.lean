-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalSemantics
public import Stochastic.Sampling.CountablePartition

@[expose] public section
namespace Stochastic.CategoricalDigits
open MeasureTheory ProbabilityTheory
open scoped ENNReal

def executionCost {M : Nat} : Option ((Fin M × Nat) × Nat) → Nat
  | none => 0
  | some result => result.1.2

/-- Unused bits from the same stream, after the actual unbounded driver stops.
On the null divergence event the definition uses the original stream. -/
def Table.remainingStream {M : Nat} (table : Table M) (bits : Nat → Bool) : Nat → Bool :=
  FairBitStream.suffix (executionCost (table.streamExecution bits)) bits

theorem Table.remaining_preimage {M : Nat} (table : Table M) (B : Set (Nat → Bool)) :
    table.remainingStream ⁻¹' B = ⋃ value : Option ((Fin M × Nat) × Nat),
      {bits | table.streamExecution bits=value} ∩ (FairBitStream.suffix (executionCost value) ⁻¹' B) := by
  ext bits
  simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨table.streamExecution bits,rfl,h⟩
  · rintro ⟨value,hvalue,h⟩
    change FairBitStream.suffix (executionCost (table.streamExecution bits)) bits ∈ B
    rw [hvalue]
    exact h

theorem Table.measurable_remainingStream {M : Nat} (table : Table M) : Measurable table.remainingStream := by
  intro B hB
  rw [table.remaining_preimage]
  apply MeasurableSet.iUnion
  intro value
  exact ((measurableSet_singleton value).preimage table.measurable_streamExecution).inter
    (hB.preimage (FairBitStream.measurable_suffix (executionCost value)))

theorem Table.remaining_atom_factor {M : Nat} (table : Table M)
    (value : Option ((Fin M × Nat) × Nat)) (B : Set (Nat → Bool)) (hB : MeasurableSet B) :
    FairBitStream.measure ({bits | table.streamExecution bits=value} ∩ table.remainingStream ⁻¹' B) =
      FairBitStream.measure {bits | table.streamExecution bits=value}*FairBitStream.measure B := by
  have he : ({bits | table.streamExecution bits=value} ∩ table.remainingStream ⁻¹' B) =
      {bits | table.streamExecution bits=value} ∩ (FairBitStream.suffix (executionCost value) ⁻¹' B) := by
    ext bits
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage]
    constructor
    · rintro ⟨hv,h⟩
      refine ⟨hv,?_⟩
      change FairBitStream.suffix (executionCost (table.streamExecution bits)) bits ∈ B at h
      rw [hv] at h
      exact h
    · rintro ⟨hv,h⟩
      refine ⟨hv,?_⟩
      change FairBitStream.suffix (executionCost (table.streamExecution bits)) bits ∈ B
      rw [hv]
      exact h
  rw [he]
  cases value with
  | none =>
    have hz := table.streamExecution_almost_sure_termination
    have hi : FairBitStream.measure ({bits | table.streamExecution bits=none} ∩
        (FairBitStream.suffix (executionCost (none : Option ((Fin M × Nat) × Nat))) ⁻¹' B))=0 := by
      apply le_zero_iff.mp
      exact (measure_mono Set.inter_subset_left).trans hz.le
    rw [hi,hz,zero_mul]
  | some result =>
    rcases result with ⟨⟨i,cost⟩,position⟩
    change FairBitStream.measure ({bits | table.streamExecution bits=some ((i,cost),position)} ∩
      (FairBitStream.suffix cost ⁻¹' B)) = _
    rw [table.streamExecution_atom_cylinder]
    by_cases hp : position=cost
    · rw [ite_eq_left hp]
      exact BitProgram.result_cost_suffix_factor (table.sampler cost) (some i) cost B hB
    · simp only [ite_eq_right hp,Set.empty_inter,measure_empty,zero_mul]

/-- The complete native result (value, query count, final source position) is
independent of the remaining fair stream; that stream has its original law. -/
theorem Table.remaining_law_and_independence {M : Nat} (table : Table M) :
    FairBitStream.measure.map table.remainingStream = FairBitStream.measure ∧
      IndepFun table.streamExecution table.remainingStream FairBitStream.measure :=
  CountablePartition.law_and_independence FairBitStream.measure table.streamExecution table.remainingStream
    FairBitStream.measure table.measurable_streamExecution table.measurable_remainingStream
      table.remaining_atom_factor

end Stochastic.CategoricalDigits
