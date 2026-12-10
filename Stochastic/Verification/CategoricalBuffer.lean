-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Verification.CategoricalBatch
public import Stochastic.Sampling.BitFiniteTape
public import Stochastic.Sampling.UntilStateT2

@[expose] public section
namespace Stochastic.CategoricalDigits

theorem Table.runUnbounded_finiteTape_of_trace {M : Nat} (table : Table M)
    (words : Array UInt64) (source : Nat → UInt64) (start fuel : Nat) (i : Fin M) (cost : Nat)
    (hagrees : ∀ j : Fin words.size, source j.val=words[j.val])
    (htrace : BitProgram.run (table.cachedSampler fuel) (BitProgram.tapeBits source start fuel)=(some i,cost))
    (hcost : start+cost ≤ words.size*64) :
    table.runUnbounded (BitProgram.finiteTapeBit words)
      (BitProgram.tapeState source start).1 (BitProgram.tapeState source start).2 =
      some (((i,cost),(BitProgram.tapeState source (start+cost)).1),
        (BitProgram.tapeState source (start+cost)).2) := by
  have : Nonempty (Fin M × Nat) := ⟨(⟨0,table.size_positive⟩,0)⟩
  unfold Table.runUnbounded
  apply Until.runBudget_stateT2_some _ fuel _ _ _ (i,cost) _ _
  rw [Table.Cursor.budget_interpret]
  change ((BitProgram.interpret (BitProgram.partialTapeBit (BitProgram.finiteReader words))
      (table.cachedSampler fuel)) (BitProgram.tapeState source start).1
      (BitProgram.tapeState source start).2).bind
    (fun ((result,finalBuffer),finalReader) => some ((acceptedWithCost 0 result,finalBuffer),finalReader)) = _
  have hc : start+(BitProgram.run (table.cachedSampler fuel)
      (BitProgram.tapeBits source start fuel)).2 ≤ words.size*64 := by rw [htrace]; exact hcost
  rw [BitProgram.interpret_partialTape _ _ source words.size start
    (BitProgram.finiteReader_agree words source hagrees) hc]
  simp only [htrace,Option.bind_some,acceptedWithCost,Option.map_some,Nat.zero_add]

theorem Weights.draw_finiteTape_bounded_of_trace {M : Nat} (data : Weights M)
    (words : Array UInt64) (source : Nat → UInt64) (start fuel : Nat)
    (result : Option (Fin M)) (cost : Nat)
    (hagrees : ∀ j : Fin words.size, source j.val=words[j.val])
    (htrace : BitProgram.run (data.cachedSampler fuel) (BitProgram.tapeBits source start fuel)=(result,cost))
    (hcost : start+cost ≤ words.size*64) :
    data.draw (some fuel) (BitProgram.finiteTapeBit words)
      (BitProgram.tapeState source start).1 (BitProgram.tapeState source start).2 =
      some (((result,cost),(BitProgram.tapeState source (start+cost)).1),
        (BitProgram.tapeState source (start+cost)).2) := by
  rw [data.draw_bounded]
  change BitProgram.interpret (BitProgram.partialTapeBit (BitProgram.finiteReader words))
    (data.cachedSampler fuel) _ _ = _
  have hc : start+(BitProgram.run (data.cachedSampler fuel)
      (BitProgram.tapeBits source start fuel)).2 ≤ words.size*64 := by rw [htrace]; exact hcost
  rw [BitProgram.interpret_partialTape _ _ source words.size start
    (BitProgram.finiteReader_agree words source hagrees) hc,htrace]

theorem Weights.draw_finiteTape_unbounded_of_trace {M : Nat} (data : Weights M)
    (words : Array UInt64) (source : Nat → UInt64) (start fuel : Nat) (i : Fin M) (cost : Nat)
    (hagrees : ∀ j : Fin words.size, source j.val=words[j.val])
    (htrace : BitProgram.run (data.cachedSampler fuel) (BitProgram.tapeBits source start fuel)=(some i,cost))
    (hcost : start+cost ≤ words.size*64) :
    data.draw none (BitProgram.finiteTapeBit words)
      (BitProgram.tapeState source start).1 (BitProgram.tapeState source start).2 =
      some (((some i,cost),(BitProgram.tapeState source (start+cost)).1),
        (BitProgram.tapeState source (start+cost)).2) := by
  have hr : data.runUnbounded (BitProgram.finiteTapeBit words)
      (BitProgram.tapeState source start).1 (BitProgram.tapeState source start).2 =
      some (((i,cost),(BitProgram.tapeState source (start+cost)).1),
        (BitProgram.tapeState source (start+cost)).2) := by
    by_cases h : ∀ j, data.weights j < data.denominator
    · simp only [Weights.cachedSampler,dite_eq_left h] at htrace
      simp only [Weights.runUnbounded,dite_eq_left h]
      exact (data.table h).runUnbounded_finiteTape_of_trace words source start fuel i cost hagrees htrace hcost
    · have he : (some (data.pureIndex h),0)=(some i,cost) := by
        simpa only [Weights.cachedSampler,dite_eq_right h,BitProgram.run] using htrace
      have hi := Option.some.inj (Prod.mk.inj he).1
      have hc := (Prod.mk.inj he).2
      simp only [Weights.runUnbounded,dite_eq_right h]
      rw [← hi,← hc]
      rfl
  change (data.runUnbounded (BitProgram.finiteTapeBit words)
    (BitProgram.tapeState source start).1 (BitProgram.tapeState source start).2).bind
      (fun (((category,queries),nextBuffer),nextReader) =>
        some (((some category,queries),nextBuffer),nextReader)) = _
  rw [hr]
  rfl

/-- Complete batch correspondence for the same doubly stateful buffered
reader used by native execution, with every exhausted draw retained. -/
theorem Weights.sampleLoop_stateT2_of_trace {M : Nat} {θ η : Type} (data : Weights M)
    (fuel : Option Nat) (coin : StateT θ (StateT η Option) Bool)
    (outputs : Nat → Option (Fin M) × Nat) (states : Nat → θ × η)
    (count start : Nat) (samples : Samples M)
    (htrace : ∀ j < count, data.draw fuel coin (states (start+j)).1 (states (start+j)).2=
      some ((outputs (start+j),(states (start+j+1)).1),(states (start+j+1)).2)) :
    data.sampleLoop fuel coin count samples (states start).1 (states start).2=
      some ((Samples.fold outputs count start samples,(states (start+count)).1),
        (states (start+count)).2) := by
  induction count generalizing start samples with
  | zero => rfl
  | succ count ih =>
      have hfirst := htrace 0 (by omega)
      simp only [Nat.add_zero] at hfirst
      have hrest : ∀ j < count, data.draw fuel coin (states (start+1+j)).1 (states (start+1+j)).2=
          some ((outputs (start+1+j),(states (start+1+j+1)).1),(states (start+1+j+1)).2) := by
        intro j hj
        have h := htrace (j+1) (by omega)
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
      change (data.draw fuel coin (states start).1 (states start).2).bind
        (fun ((result,nextSource),nextReader) =>
          data.sampleLoop fuel coin count (samples.push result) nextSource nextReader) = _
      rw [hfirst,Option.bind_some]
      simpa only [Samples.fold,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using ih (start+1) (samples.push (outputs start)) hrest

end Stochastic.CategoricalDigits
