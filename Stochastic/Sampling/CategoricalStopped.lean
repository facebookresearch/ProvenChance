-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalWeights
public import Stochastic.Sampling.BitPrefix

@[expose] public section
namespace Stochastic.CategoricalDigits
open MeasureTheory
open scoped ENNReal

theorem Table.observe_at_accepted_cost {M : Nat} (table : Table M) (fuel depth : Nat)
    (state : Fin (table.active depth)) (bits : Nat → Bool) (i : Fin M) (cost : Nat)
    (h : table.observe fuel depth state bits = (some i,cost)) :
    table.observe cost depth state bits = (some i,cost) := by
  induction fuel generalizing depth state bits cost with
  | zero => cases h
  | succ fuel ih =>
    rw [table.observe_step] at h
    cases hs : table.childrenEquiv depth (state,bits 0) with
    | inl leaf =>
      rw [hs] at h
      change (some (table.leafEquiv depth leaf).val,1) = (some i,cost) at h
      have hc : cost=1 := (congrArg Prod.snd h).symm
      rw [hc] at h
      rw [hc,table.observe_step]
      rw [hs]
      exact h
    | inr next =>
      rw [hs] at h
      have hc : cost=(table.observe fuel (depth+1) next (fun n => bits (n+1))).2+1 :=
        (congrArg Prod.snd h).symm
      have hv : (table.observe fuel (depth+1) next (fun n => bits (n+1))).1 = some i :=
        congrArg Prod.fst h
      have hchild := ih (depth+1) next (fun n => bits (n+1))
        (table.observe fuel (depth+1) next (fun n => bits (n+1))).2 (Prod.ext hv rfl)
      rw [hc,table.observe_step,hs]
      change BitProgram.increment (table.observe
        (table.observe fuel (depth+1) next (fun n => bits (n+1))).2
        (depth+1) next (fun n => bits (n+1))) = _
      rw [hchild]
      rfl

/-- The value-and-cost event of the unbounded sampler is exactly the
finite-prefix event at that cost, without conditioning away nontermination. -/
theorem Table.outcome_cost_event {M : Nat} (table : Table M) (i : Fin M) (cost : Nat) :
    {bits | table.outcome bits = some i ∧ table.queryCost bits = (cost:ENNReal)} =
      {bits | table.prefixRun cost bits = (some i,cost)} := by
  ext bits
  constructor
  · rintro ⟨hv,hcost⟩
    obtain ⟨fuel,hfuel⟩ := (table.outcome_some_iff bits i).mp hv
    have hc := table.queryCost_of_accepted fuel bits (by rw [hfuel]; exact Option.some_ne_none i)
    rw [hcost] at hc
    have he : (table.prefixRun fuel bits).2 = cost := by exact_mod_cast hc.symm
    have hr : table.prefixRun fuel bits = (some i,cost) := Prod.ext hfuel he
    exact table.observe_at_accepted_cost fuel 0 _ bits i cost hr
  · intro h
    have hn : (table.prefixRun cost bits).1 ≠ none := by rw [h]; exact Option.some_ne_none i
    refine ⟨?_,?_⟩
    · rw [table.outcome_of_accepted cost bits hn,h]
    · rw [table.queryCost_of_accepted cost bits hn,h]

/-- Reusing the suffix after a variable-length categorical draw preserves
its law and independence from every exact value-and-cost atom. -/
theorem Table.stopped_suffix_atom_factor {M : Nat} (table : Table M) (i : Fin M) (cost : Nat)
    (B : Set (Nat → Bool)) (hB : MeasurableSet B) :
    FairBitStream.measure ({bits | table.outcome bits=some i ∧ table.queryCost bits=(cost:ENNReal)} ∩
      (FairBitStream.suffix cost ⁻¹' B)) =
      FairBitStream.measure {bits | table.outcome bits=some i ∧ table.queryCost bits=(cost:ENNReal)}*
        FairBitStream.measure B := by
  rw [table.outcome_cost_event]
  exact BitProgram.result_cost_suffix_factor (table.sampler cost) (some i) cost B hB

end Stochastic.CategoricalDigits
