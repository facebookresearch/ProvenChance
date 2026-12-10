-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalNative
public import Stochastic.Sampling.UntilStateT
public import Stochastic.Sampling.BitStreamExecution
public import Stochastic.Sampling.CategoricalStopped

@[expose] public section
namespace Stochastic.CategoricalDigits
open MeasureTheory
open scoped ENNReal

/-- Interpret the actual unbounded driver on an infinite bit stream. The
Option bottom represents divergence of the least fixed point. -/
def Table.streamExecution {M : Nat} (table : Table M) (bits : Nat → Bool) :
    Option ((Fin M × Nat) × Nat) :=
  (table.runUnbounded (BitProgram.streamBit bits)) 0

theorem Table.stream_budget {M : Nat} (table : Table M) (bits : Nat → Bool) (fuel : Nat) :
    (Until.runBudget (Table.Cursor.step (BitProgram.streamBit bits)) fuel (Table.Cursor.initial table)) 0 =
      some ((table.prefixRun fuel bits).1.map (fun i => (i,(table.prefixRun fuel bits).2)),
        (table.prefixRun fuel bits).2) := by
  rw [Table.Cursor.budget_interpret]
  change ((BitProgram.interpret (BitProgram.streamBit bits) (table.cachedSampler fuel)) >>=
    (fun result => pure (acceptedWithCost 0 result))) 0 = _
  rw [table.cachedSampler_correct]
  change ((BitProgram.interpret (BitProgram.streamBit bits) (table.sampler fuel)) 0).bind
    (fun (result,position) => some (acceptedWithCost 0 result,position)) = _
  rw [BitProgram.interpret_stream]
  simp only [Option.bind_some,acceptedWithCost,Nat.zero_add]
  rfl

theorem Table.streamExecution_some_iff {M : Nat} (table : Table M) (bits : Nat → Bool)
    (i : Fin M) (cost position : Nat) :
    table.streamExecution bits = some ((i,cost),position) ↔
      ∃ fuel, table.prefixRun fuel bits = (some i,cost) ∧ position=cost := by
  have : Nonempty (Fin M × Nat) := ⟨(⟨0,table.size_positive⟩,0)⟩
  unfold Table.streamExecution Table.runUnbounded
  rw [Until.run_stateT_some_iff_budget]
  simp_rw [table.stream_budget]
  constructor
  · rintro ⟨fuel,h⟩
    have h' : (table.prefixRun fuel bits).1.map (fun i => (i,(table.prefixRun fuel bits).2)) = some (i,cost) ∧
        (table.prefixRun fuel bits).2=position := by simpa only [Option.some.injEq,Prod.mk.injEq] using h
    obtain ⟨j,hj,hjc⟩ := Option.map_eq_some_iff.mp h'.1
    have he : j=i ∧ (table.prefixRun fuel bits).2=cost := Prod.mk.inj hjc
    refine ⟨fuel,Prod.ext ?_ he.2,?_⟩
    · exact hj.trans (congrArg some he.1)
    · exact h'.2.symm.trans he.2
  · rintro ⟨fuel,h,hposition⟩
    refine ⟨fuel,?_⟩
    rw [h,hposition]
    rfl

theorem Table.streamExecution_value {M : Nat} (table : Table M) (bits : Nat → Bool) (i : Fin M) :
    (table.streamExecution bits).map (fun result => result.1.1) = some i ↔ table.outcome bits=some i := by
  rw [Option.map_eq_some_iff,table.outcome_some_iff]
  constructor
  · rintro ⟨⟨⟨j,cost⟩,position⟩,h,hj⟩
    change j=i at hj
    subst j
    obtain ⟨fuel,hfuel,_⟩ := (table.streamExecution_some_iff bits i cost position).mp h
    exact ⟨fuel,congrArg Prod.fst hfuel⟩
  · rintro ⟨fuel,hfuel⟩
    have hc : table.prefixRun fuel bits=(some i,(table.prefixRun fuel bits).2) := Prod.ext hfuel rfl
    exact ⟨((i,(table.prefixRun fuel bits).2),(table.prefixRun fuel bits).2),
      (table.streamExecution_some_iff bits i _ _).mpr ⟨fuel,hc,rfl⟩,rfl⟩

/-- The native driver instantiated with the ideal bit stream has the same
complete output as the measured infinite sampler, including divergence. -/
theorem Table.streamExecution_outcome {M : Nat} (table : Table M) (bits : Nat → Bool) :
    (table.streamExecution bits).map (fun result => result.1.1) = table.outcome bits := by
  cases h : table.outcome bits with
  | none =>
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro i hi
    have he : (table.streamExecution bits).map (fun result => result.1.1)=some i := hi
    have hv := (table.streamExecution_value bits i).mp he
    rw [h] at hv
    contradiction
  | some i => exact (table.streamExecution_value bits i).mpr h


/-- The cost of actual unbounded execution, with divergence charged infinity. -/
noncomputable def Table.streamCost {M : Nat} (table : Table M) (bits : Nat → Bool) : ENNReal :=
  match table.streamExecution bits with
  | none => ∞
  | some result => result.1.2

theorem Table.streamCost_eq_queryCost {M : Nat} (table : Table M) (bits : Nat → Bool) :
    table.streamCost bits = table.queryCost bits := by
  cases h : table.streamExecution bits with
  | none =>
    have hout : table.outcome bits=none := by
      rw [← table.streamExecution_outcome bits,h]
      rfl
    rw [Table.streamCost,h,table.queryCost_of_divergence bits hout]
  | some result =>
    rcases result with ⟨⟨i,cost⟩,position⟩
    obtain ⟨fuel,hfuel,_⟩ := (table.streamExecution_some_iff bits i cost position).mp h
    have ha : (table.prefixRun fuel bits).1 ≠ none := by rw [hfuel]; exact Option.some_ne_none i
    rw [Table.streamCost,h,table.queryCost_of_accepted fuel bits ha,hfuel]

theorem Table.stream_cost_entropy_window {M : Nat} (table : Table M) :
    table.entropy ≤ (∫⁻ bits, table.streamCost bits ∂FairBitStream.measure).toReal ∧
      (∫⁻ bits, table.streamCost bits ∂FairBitStream.measure).toReal < table.entropy+2 := by
  simp_rw [table.streamCost_eq_queryCost]
  exact table.actual_cost_entropy_window

/-- An accepted native value-and-cost atom consumes exactly its cost bits. -/
theorem Table.streamExecution_atom_cylinder {M : Nat} (table : Table M) (i : Fin M)
    (cost position : Nat) :
    {bits | table.streamExecution bits = some ((i,cost),position)} =
      if position=cost then {bits | table.prefixRun cost bits=(some i,cost)} else ∅ := by
  ext bits
  by_cases hp : position=cost
  · simp only [hp,↓reduceIte,Set.mem_ofPred_eq]
    rw [table.streamExecution_some_iff]
    constructor
    · rintro ⟨fuel,hfuel,_⟩
      exact table.observe_at_accepted_cost fuel 0 _ bits i cost hfuel
    · intro h
      exact ⟨cost,h,rfl⟩
  · simp only [ite_eq_right hp,Set.mem_empty_iff_false,Set.mem_ofPred_eq]
    rw [table.streamExecution_some_iff]
    constructor
    · rintro ⟨_,_,h⟩
      exact hp h
    · intro h
      exact False.elim h


theorem Table.streamExecution_none_iff {M : Nat} (table : Table M) (bits : Nat → Bool) :
    table.streamExecution bits=none ↔ table.outcome bits=none := by
  rw [← table.streamExecution_outcome bits,Option.map_eq_none_iff]

theorem Table.measurable_streamExecution {M : Nat} (table : Table M) : Measurable table.streamExecution := by
  have hm : ∀ value : Option ((Fin M × Nat) × Nat),
      MeasurableSet {bits | table.streamExecution bits=value} := by
    intro value
    cases value with
    | none =>
      have he : {bits | table.streamExecution bits=none}={bits | table.outcome bits=none} := by
        ext bits
        exact table.streamExecution_none_iff bits
      rw [he]
      exact (measurableSet_singleton none).preimage table.measurable_outcome
    | some result =>
      rcases result with ⟨⟨i,cost⟩,position⟩
      rw [table.streamExecution_atom_cylinder]
      split_ifs
      · exact (measurableSet_singleton (some i,cost)).preimage (table.measurable_prefixRun cost)
      · exact MeasurableSet.empty
  intro A _
  have he : table.streamExecution ⁻¹' A=⋃ value ∈ A,{bits | table.streamExecution bits=value} := by
    ext bits
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨table.streamExecution bits,h,rfl⟩
    · rintro ⟨value,h,hv⟩
      exact hv.symm ▸ h
  rw [he]
  exact MeasurableSet.iUnion (fun value => MeasurableSet.iUnion (fun _ => hm value))

theorem Table.streamExecution_almost_sure_termination {M : Nat} (table : Table M) :
    FairBitStream.measure {bits | table.streamExecution bits=none}=0 := by
  have he : {bits | table.streamExecution bits=none}={bits | table.outcome bits=none} := by
    ext bits
    exact table.streamExecution_none_iff bits
  rw [he]
  exact table.almost_sure_termination

end Stochastic.CategoricalDigits
