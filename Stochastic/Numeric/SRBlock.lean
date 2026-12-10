-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Research.SRFixedInput

@[expose] public section

/-! Fixed SR input blocks with an arbitrary positive number of half-unit
addends. All arithmetic is the same stored binary64 FloatLib runtime as
the one-word pairwise example; no addend depends on earlier randomness. -/

namespace Stochastic.Numeric.SRBlock

open SRIEEE SRFixedInput
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def halfRun {k : Nat} (entropy : Fin k → Nat) :
    (count start : Nat) → start+count ≤ k → Model FloatFormat.binary64 → Option (Model FloatFormat.binary64)
  | 0,_,_,state => some state
  | count+1,start,bound,state => do
      let state ← add (entropy ⟨start,by omega⟩) state half
      halfRun entropy count (start+1) (by omega) state

def upCount {k : Nat} (entropy : Fin k → Nat) : (count start : Nat) → start+count ≤ k → Nat
  | 0,_,_ => 0
  | count+1,start,bound => up (entropy ⟨start,by omega⟩)+upCount entropy count (start+1) (by omega)

theorem upCount_le {k : Nat} (entropy : Fin k → Nat) (count start : Nat) (bound : start+count ≤ k) :
    upCount entropy count start bound ≤ count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    exact (Nat.add_le_add (up_le _) (ih _ _)).trans (by omega)

theorem halfRun_eq {k : Nat} (entropy : Fin k → Nat) (count start : Nat) (bound : start+count ≤ k)
    (offset : Nat) (ho : offset+count+1 < base) :
    halfRun entropy count start bound (small offset) =
      some (small (offset+upCount entropy count start bound)) := by
  induction count generalizing start offset with
  | zero => rfl
  | succ count ih =>
    rw [halfRun,add_half _ offset (by omega)]
    change halfRun entropy count (start+1) (by omega)
      (small (offset+up (entropy ⟨start,by omega⟩))) = _
    rw [ih _ _ _ (by have h := up_le (entropy ⟨start,by omega⟩); omega)]
    apply congrArg (fun n : Nat => some (small n))
    simp only [upCount,Nat.add_assoc]

def units (k count : Nat) : Nat := if k%2 = 0 then count/2 else (count+1)/2

theorem units_le (k count : Nat) : units k count ≤ count+1 := by
  unfold units
  split_ifs <;> omega

theorem double_units (k count : Nat) :
    2*units k count = if k%2 = 0 then count-count%2 else count+count%2 := by
  have h := Nat.mod_lt count (by decide : 0 < 2)
  unfold units
  split_ifs <;> omega

theorem doubled_rounding (k count r : Nat) :
    2*((2*r+count)/2+(if (k+count)%2 < (2*r+count)%2 then 1 else 0)) = 2*(r+units k count) := by
  have hk := Nat.mod_lt k (by decide : 0 < 2)
  have hc := Nat.mod_lt count (by decide : 0 < 2)
  unfold units
  split_ifs <;> omega

def prefixEntropy {k : Nat} (entropy : Fin (k+2) → Nat) (i : Fin k) : Nat :=
  entropy ⟨i.val,by omega⟩

def countUp {k : Nat} (entropy : Fin (k+2) → Nat) : Nat :=
  upCount (prefixEntropy entropy) k 0 (by omega)

theorem countUp_le {k : Nat} (entropy : Fin (k+2) → Nat) : countUp entropy ≤ k :=
  upCount_le _ _ _ _

def block {k : Nat} (entropy : Fin (k+2) → Nat) (state : Model FloatFormat.binary64) :
    Option (Model FloatFormat.binary64) := do
  let state ← halfRun (prefixEntropy entropy) k 0 (by omega) state
  let state ← add (entropy ⟨k,by omega⟩) state (small 0)
  add (entropy (Fin.last (k+1))) state negativeBase

theorem block_eq {k : Nat} (entropy : Fin (k+2) → Nat) (r : Nat) (hr : 2*r+k+4 < base)
    (hparity : entropy ⟨k,by omega⟩%2 = (k+countUp entropy)%2) :
    block entropy (small (2*r)) = some (small (2*(r+units k (countUp entropy)))) := by
  have hc := countUp_le entropy
  unfold block
  rw [halfRun_eq _ k 0 (by omega) (2*r) (by omega)]
  change (do
    let state ← add (entropy ⟨k,by omega⟩) (small (2*r+countUp entropy)) (small 0)
    add (entropy (Fin.last (k+1))) state negativeBase) = _
  rw [add_base _ (2*r+countUp entropy) (by omega)]
  change add (entropy (Fin.last (k+1)))
    (large ((2*r+countUp entropy)/2+
      (if entropy ⟨k,by omega⟩%2 < (2*r+countUp entropy)%2 then 1 else 0))) negativeBase = _
  have hdouble := doubled_rounding k (countUp entropy) r
  rw [hparity]
  have hsafe : 2*((2*r+countUp entropy)/2+
      (if (k+countUp entropy)%2 < (2*r+countUp entropy)%2 then 1 else 0)) < base := by
    rw [hdouble,Nat.mul_add,double_units]
    split_ifs <;> omega
  have hs := subtract_base (entropy (Fin.last (k+1))) _ hsafe
  exact hs.trans (congrArg (fun n : Nat => some (small n)) hdouble)

end Stochastic.Numeric.SRBlock
