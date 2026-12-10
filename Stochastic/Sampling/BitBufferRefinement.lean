-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.BitExecution

@[expose] public section

/-! The actual buffered-bit interpreter refines the finite fair-bit model.
Every consumed bit, retained buffer offset and word request count is tracked.
The same `bufferedBit` and `interpret` definitions are instantiated with IO
by `executeFromSource` and with a fixed word tape by the model below. -/

namespace Stochastic.BitProgram

def wordTape (source : Nat → UInt64) : StateM Nat UInt64 :=
  fun index => (source index,index+1)

def tapeBit (source : Nat → UInt64) : StateT Buffer (StateM Nat) Bool :=
  bufferedBit (wordTape source)

def tapeBitAt (source : Nat → UInt64) (index : Nat) : Bool :=
  (source (index/64)).toBitVec.getLsbD (index%64)

def tapeState (source : Nat → UInt64) (used : Nat) : Buffer × Nat :=
  if used = 0 then ({},0)
  else
    let index := (used-1)/64
    let offset := (used-1)%64+1
    (⟨source index,⟨offset,by have := Nat.mod_lt (used-1) (by decide : 0 < 64); omega⟩,
      index+1⟩,index+1)

theorem tapeState_zero (source : Nat → UInt64) : tapeState source 0 = ({},0) := rfl

theorem tapeBit_step (source : Nat → UInt64) (used : Nat) :
    tapeBit source (tapeState source used).1 (tapeState source used).2 =
      ((tapeBitAt source used,(tapeState source (used+1)).1),(tapeState source (used+1)).2) := by
  by_cases hz : used = 0
  · subst used
    rfl
  · have hu : 0 < used := Nat.pos_of_ne_zero hz
    have hr := Nat.mod_lt (used-1) (by decide : 0 < 64)
    by_cases havail : (used-1)%64+1 < 64
    · have hdiv : used/64 = (used-1)/64 := by omega
      have hmod : used%64 = (used-1)%64+1 := by omega
      have hn : used+1 ≠ 0 := by omega
      simp only [tapeBit,bufferedBit,tapeState,hz,hn,↓reduceIte,pop,dite_eq_left havail,
        tapeBitAt,hdiv,hmod,Nat.add_sub_cancel]
      rfl
    · have he : (used-1)%64+1 = 64 := by omega
      have hdiv : used/64 = (used-1)/64+1 := by omega
      have hmod : used%64 = 0 := by omega
      have hn : used+1 ≠ 0 := by omega
      simp only [tapeBit,bufferedBit,tapeState,hz,hn,↓reduceIte,pop,he,Nat.lt_irrefl,
        dite_eq_right not_false,freshBit,refill,tapeBitAt,hdiv,hmod,Nat.add_sub_cancel]
      rfl

def tapeBits (source : Nat → UInt64) (start budget : Nat) : Fin budget → Bool :=
  fun i => tapeBitAt source (start+i.val)

theorem tapeBits_cons (source : Nat → UInt64) (start budget : Nat) :
    tapeBits source start (budget+1) = Fin.cons (tapeBitAt source start)
      (tapeBits source (start+1) budget) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [tapeBits,Fin.cons_zero,Nat.add_zero,Fin.val_zero]
  · simp only [tapeBits,Fin.cons_succ,Fin.val_succ]
    congr 1
    omega

theorem interpret_tape {α : Type} {n : Nat} (p : BitProgram α n)
    (source : Nat → UInt64) (start : Nat) :
    interpret (tapeBit source) p (tapeState source start).1 (tapeState source start).2 =
      ((run p (tapeBits source start n),
        (tapeState source (start+(run p (tapeBits source start n)).2)).1),
        (tapeState source (start+(run p (tapeBits source start n)).2)).2) := by
  induction p generalizing start with
  | pure value => simp only [interpret,run,Nat.add_zero]; rfl
  | @draw n next ih =>
    change (let output := tapeBit source (tapeState source start).1 (tapeState source start).2
      let rest := interpret (tapeBit source) (next output.1.1) output.1.2 output.2
      ((increment rest.1.1,rest.1.2),rest.2)) = _
    rw [tapeBit_step]
    dsimp only
    rw [ih]
    rw [tapeBits_cons,run_cons]
    simp only [increment,Nat.add_assoc,Nat.add_comm]

theorem tapeState_requests (source : Nat → UInt64) (used : Nat) :
    (tapeState source used).1.requests = (used+63)/64 := by
  by_cases hz : used = 0
  · subst used; rfl
  · simp only [tapeState,hz,↓reduceIte]
    omega

theorem interpret_tape_budget {α : Type} {n : Nat} (p : BitProgram α n)
    (source : Nat → UInt64) :
    (interpret (tapeBit source) p {} 0).1.2.requests ≤ (n+63)/64 := by
  have h := interpret_tape p source 0
  rw [tapeState_zero] at h
  rw [h]
  simp only [Nat.zero_add]
  rw [tapeState_requests]
  have hc := query_bound p (tapeBits source 0 n)
  omega

end Stochastic.BitProgram
