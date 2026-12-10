-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.SRIEEE
public import Stochastic.Randomness.SRSeed

@[expose] public section

/-! Recursive binary64 stochastic summation with fixed input blocks
`[1/2,1/2,2^52,-2^52]`. The exact rational is rounded at each addition by
FloatLib's policy runtime. No operand depends on the seed or earlier rounding
choices. Bounded counters prevent reading a generator outside its proved
binary-field horizon. -/

namespace Stochastic.SRFixedInput

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open Numeric.SRIEEE
open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

def up (entropy : Nat) : Nat := if entropy%2 = 0 then 1 else 0

theorem up_le (entropy : Nat) : up entropy ≤ 1 := by unfold up; split_ifs <;> omega

theorem up_complement (entropy : Nat) : up entropy+entropy%2 = 1 := by
  have h := Nat.mod_lt entropy (by decide : 0 < 2)
  unfold up
  split_ifs <;> omega

def block (entropy : Fin 4 → Nat) (state : Model FloatFormat.binary64) :
    Option (Model FloatFormat.binary64) := do
  let state ← add (entropy 0) state half
  let state ← add (entropy 1) state half
  let state ← add (entropy 2) state (small 0)
  add (entropy 3) state negativeBase

theorem up_div (r e0 e1 : Nat) :
    (2*r+up e0+up e1)/2 = r+up e0*up e1 := by
  have h0 := up_le e0
  have h1 := up_le e1
  by_cases ha : up e0 = 0 <;> by_cases hb : up e1 = 0
  · simp only [ha,hb,Nat.add_zero,Nat.zero_mul]
    omega
  · have hb1 : up e1 = 1 := by omega
    simp only [ha,hb1,Nat.zero_mul,Nat.add_zero]
    omega
  · have ha1 : up e0 = 1 := by omega
    simp only [ha1,hb,Nat.mul_zero,Nat.add_zero]
    omega
  · have ha1 : up e0 = 1 := by omega
    have hb1 : up e1 = 1 := by omega
    simp only [ha1,hb1,Nat.one_mul]
    omega

theorem block_eq (entropy : Fin 4 → Nat) (r : Nat) (hr : 2*r+4 < base)
    (hparity : entropy 2%2 = (entropy 0%2+entropy 1%2)%2) :
    block entropy (small (2*r)) = some (small (2*(r+up (entropy 0)*up (entropy 1)))) := by
  have h0 := up_le (entropy 0)
  have h1 := up_le (entropy 1)
  have hc0 := up_complement (entropy 0)
  have hc1 := up_complement (entropy 1)
  have hpar : entropy 2%2 = (2*r+up (entropy 0)+up (entropy 1))%2 := by omega
  unfold block
  rw [add_half (entropy 0) (2*r) (by omega)]
  change (do
    let state ← add (entropy 1) (small (2*r+up (entropy 0))) half
    let state ← add (entropy 2) state (small 0)
    add (entropy 3) state negativeBase) = _
  rw [add_half (entropy 1) (2*r+up (entropy 0)) (by omega)]
  change (do
    let state ← add (entropy 2) (small (2*r+up (entropy 0)+up (entropy 1))) (small 0)
    add (entropy 3) state negativeBase) = _
  rw [add_base (entropy 2) (2*r+up (entropy 0)+up (entropy 1)) (by omega)]
  change add (entropy 3)
    (large ((2*r+up (entropy 0)+up (entropy 1))/2+
      (if entropy 2%2 < (2*r+up (entropy 0)+up (entropy 1))%2 then 1 else 0))) negativeBase = _
  rw [hpar]
  simp only [lt_self_iff_false,↓reduceIte,Nat.add_zero,up_div]
  have hw : up (entropy 0)*up (entropy 1) ≤ 1 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul h0 h1
  exact subtract_base (entropy 3) _ (by omega)

def win (entropy : Fin 4 → Nat) : Nat := up (entropy 0)*up (entropy 1)

theorem win_le (entropy : Fin 4 → Nat) : win entropy ≤ 1 := by
  exact (Nat.mul_le_mul (up_le _) (up_le _)).trans (by decide)

def runFrom {B : Nat} (entropy : Fin B → Fin 4 → Nat) :
    (count start : Nat) → start+count ≤ B → Model FloatFormat.binary64 → Option (Model FloatFormat.binary64)
  | 0,_,_,state => some state
  | count+1,start,bound,state => do
      let state ← block (entropy ⟨start,by omega⟩) state
      runFrom entropy count (start+1) (by omega) state

def winsFrom {B : Nat} (entropy : Fin B → Fin 4 → Nat) :
    (count start : Nat) → start+count ≤ B → Nat
  | 0,_,_ => 0
  | count+1,start,bound => win (entropy ⟨start,by omega⟩)+winsFrom entropy count (start+1) (by omega)

theorem winsFrom_le {B : Nat} (entropy : Fin B → Fin 4 → Nat)
    (count start : Nat) (bound : start+count ≤ B) : winsFrom entropy count start bound ≤ count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    exact (Nat.add_le_add (win_le _) (ih _ _)).trans (by omega)

theorem runFrom_eq {B : Nat} (entropy : Fin B → Fin 4 → Nat)
    (hparity : ∀ i, entropy i 2%2 = (entropy i 0%2+entropy i 1%2)%2)
    (count start : Nat) (bound : start+count ≤ B) (r : Nat) (hr : 2*(r+count)+4 < base) :
    runFrom entropy count start bound (small (2*r)) =
      some (small (2*(r+winsFrom entropy count start bound))) := by
  induction count generalizing start r with
  | zero => rfl
  | succ count ih =>
    rw [runFrom,block_eq _ r (by omega) (hparity _)]
    change runFrom entropy count (start+1) (by omega)
      (small (2*(r+win (entropy ⟨start,by omega⟩)))) = _
    rw [ih _ _ _ (by have hw := win_le (entropy ⟨start,by omega⟩); omega)]
    apply congrArg (fun n : Nat => some (small n))
    simp only [winsFrom,Nat.add_assoc]

def entropy {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1)
    (i : Fin B) (j : Fin 4) : Nat :=
  (SRSeed.word source (SRSeed.point (Fin.castLE horizon i) j)).toNat

theorem entropy_parity {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) (i : Fin B) :
    entropy horizon source i 2%2 = (entropy horizon source i 0%2+entropy horizon source i 1%2)%2 :=
  SRSeed.block_parity source (Fin.castLE horizon i)

def evaluate {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) :
    Option (Model FloatFormat.binary64) :=
  runFrom (entropy horizon source) B 0 (by omega) (small 0)

theorem evaluate_eq {B : Nat} (horizon : B ≤ 2^30) (source : EntropyVector.Words 1) :
    evaluate horizon source =
      some (small (2*winsFrom (entropy horizon source) B 0 (by omega))) := by
  have hb : 2*(0+B)+4 < base := by
    change B ≤ 1073741824 at horizon
    change 2*(0+B)+4 < 4503599627370496
    omega
  unfold evaluate
  simpa only [Nat.mul_zero,Nat.zero_add] using
    runFrom_eq _ (entropy_parity horizon source) B 0 (by omega) 0 hb

end Stochastic.SRFixedInput
