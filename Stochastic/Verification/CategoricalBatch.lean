-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Verification.CategoricalTrace
public import Stochastic.Sampling.CategoricalBatch

@[expose] public section
namespace Stochastic.CategoricalDigits

/-- An accepted cached prefix certifies unbounded execution from any source
position, with no extra queries before or after that prefix. -/
theorem Table.runUnbounded_stream_of_trace {M : Nat} (table : Table M)
    (bits : Nat → Bool) (position fuel : Nat) (i : Fin M) (cost : Nat)
    (htrace : BitProgram.run (table.cachedSampler fuel) (fun j => bits (position+j.val))=(some i,cost)) :
    table.runUnbounded (BitProgram.streamBit bits) position=some ((i,cost),position+cost) := by
  have : Nonempty (Fin M × Nat) := ⟨(⟨0,table.size_positive⟩,0)⟩
  unfold Table.runUnbounded
  apply Until.runBudget_stateT_some _ fuel _ position (i,cost) (position+cost)
  rw [Table.Cursor.budget_interpret]
  change ((BitProgram.interpret (BitProgram.streamBit bits) (table.cachedSampler fuel)) position).bind
    (fun (result,finalPosition) => some (acceptedWithCost 0 result,finalPosition)) = _
  rw [BitProgram.interpret_stream,htrace]
  simp only [Option.bind_some,acceptedWithCost,Option.map_some,Nat.zero_add]

theorem Weights.draw_stream_unbounded_of_trace {M : Nat} (data : Weights M)
    (bits : Nat → Bool) (position fuel : Nat) (i : Fin M) (cost : Nat)
    (htrace : BitProgram.run (data.cachedSampler fuel) (fun j => bits (position+j.val))=(some i,cost)) :
    data.draw none (BitProgram.streamBit bits) position=some ((some i,cost),position+cost) := by
  have hr : data.runUnbounded (BitProgram.streamBit bits) position=some ((i,cost),position+cost) := by
    by_cases h : ∀ j, data.weights j < data.denominator
    · simp only [Weights.cachedSampler,dite_eq_left h] at htrace
      simp only [Weights.runUnbounded,dite_eq_left h]
      exact (data.table h).runUnbounded_stream_of_trace bits position fuel i cost htrace
    · have he : (some (data.pureIndex h),0)=(some i,cost) := by
        simpa only [Weights.cachedSampler,dite_eq_right h,BitProgram.run] using htrace
      have hi := Option.some.inj (Prod.mk.inj he).1
      have hc := (Prod.mk.inj he).2
      simp only [Weights.runUnbounded,dite_eq_right h]
      rw [← hi,← hc]
      rfl
  change ((data.runUnbounded (BitProgram.streamBit bits)) position).bind
    (fun ((category,queries),next) => some ((some category,queries),next)) = _
  rw [hr]
  rfl

theorem Weights.draw_stream_bounded_of_trace {M : Nat} (data : Weights M)
    (bits : Nat → Bool) (position fuel : Nat) (result : Option (Fin M)) (cost : Nat)
    (htrace : BitProgram.run (data.cachedSampler fuel) (fun j => bits (position+j.val))=(result,cost)) :
    data.draw (some fuel) (BitProgram.streamBit bits) position=some ((result,cost),position+cost) := by
  rw [data.draw_stream_bounded,htrace]

def Samples.fold {M : Nat} (outputs : Nat → Option (Fin M) × Nat) : Nat → Nat → Samples M → Samples M
  | 0,_,samples => samples
  | count+1,start,samples => Samples.fold outputs count (start+1) (samples.push (outputs start))

/-- Checked batches compose without evaluating their full accumulated history. -/
theorem Samples.fold_add {M : Nat} (outputs : Nat → Option (Fin M) × Nat)
    (first second start : Nat) (samples : Samples M) :
    Samples.fold outputs (first+second) start samples =
      Samples.fold outputs second (start+first) (Samples.fold outputs first start samples) := by
  induction first generalizing start samples with
  | zero => simp only [Nat.zero_add,Nat.add_zero,Samples.fold]
  | succ first ih =>
      rw [Nat.succ_add]
      change Samples.fold outputs (first+second) (start+1) (samples.push (outputs start)) =
        Samples.fold outputs second (start+(first+1))
          (Samples.fold outputs first (start+1) (samples.push (outputs start)))
      rw [ih]
      congr 1
      omega

/-- Checking every draw in order certifies the actual tail-recursive batch,
including the final state of its shared source. -/
theorem Weights.sampleLoop_of_trace {M : Nat} {θ : Type} (data : Weights M)
    (fuel : Option Nat) (coin : StateT θ Option Bool)
    (outputs : Nat → Option (Fin M) × Nat) (states : Nat → θ)
    (count start : Nat) (samples : Samples M)
    (htrace : ∀ j < count, data.draw fuel coin (states (start+j))=
      some (outputs (start+j),states (start+j+1))) :
    data.sampleLoop fuel coin count samples (states start)=
      some (Samples.fold outputs count start samples,states (start+count)) := by
  induction count generalizing start samples with
  | zero => rfl
  | succ count ih =>
      have hfirst := htrace 0 (by omega)
      simp only [Nat.add_zero] at hfirst
      have hrest : ∀ j < count, data.draw fuel coin (states (start+1+j))=
          some (outputs (start+1+j),states (start+1+j+1)) := by
        intro j hj
        have h := htrace (j+1) (by omega)
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
      change (data.draw fuel coin (states start)).bind
        (fun (result,next) => data.sampleLoop fuel coin count (samples.push result) next) = _
      rw [hfirst,Option.bind_some]
      simpa only [Samples.fold,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using ih (start+1) (samples.push (outputs start)) hrest

end Stochastic.CategoricalDigits
