-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.SRBlockCount

@[expose] public section

/-! Recursive fixed-input binary64 stochastic rounding from a k-wise word
stream. Every block has `k` copies of `1/2`, followed by `2^52` and `-2^52`.
The source contains `B*(k+1)` independent 32-bit coefficients; the last source
word may contain an unused digit. No rounding operand depends on the source. -/

namespace Stochastic.SRGeneralInput

open Numeric.SRIEEE Numeric.SRBlock
open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def runFrom {B k : Nat} (entropy : Fin B → Fin (k+2) → Nat) :
    (count start : Nat) → start+count ≤ B → Model FloatFormat.binary64 → Option (Model FloatFormat.binary64)
  | 0,_,_,state => some state
  | count+1,start,bound,state => do
      let state ← Numeric.SRBlock.block (entropy ⟨start,by omega⟩) state
      runFrom entropy count (start+1) (by omega) state

def unitsFrom {B k : Nat} (entropy : Fin B → Fin (k+2) → Nat) :
    (count start : Nat) → start+count ≤ B → Nat
  | 0,_,_ => 0
  | count+1,start,bound =>
      units k (countUp (entropy ⟨start,by omega⟩))+unitsFrom entropy count (start+1) (by omega)

theorem unitsFrom_le {B k : Nat} (entropy : Fin B → Fin (k+2) → Nat)
    (count start : Nat) (bound : start+count ≤ B) : unitsFrom entropy count start bound ≤ count*(k+1) := by
  induction count generalizing start with
  | zero => exact Nat.zero_le _
  | succ count ih =>
    have hu : units k (countUp (entropy ⟨start,by omega⟩)) ≤ k+1 :=
      (units_le _ _).trans (Nat.add_le_add_right (countUp_le _) 1)
    exact (Nat.add_le_add hu (ih _ _)).trans (by rw [Nat.succ_mul count (k+1)]; omega)

theorem unitsFrom_eq_sum {B k : Nat} (entropy : Fin B → Fin (k+2) → Nat)
    (count start : Nat) (bound : start+count ≤ B) :
    unitsFrom entropy count start bound =
      ∑ i : Fin count, units k (countUp (entropy ⟨start+i.val,by have hi := i.isLt; omega⟩)) := by
  induction count generalizing start with
  | zero => simp only [unitsFrom,Fin.sum_univ_zero]
  | succ count ih =>
    rw [unitsFrom,ih,Fin.sum_univ_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun j : Fin B => units k (countUp (entropy j)))
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

theorem runFrom_eq {B k : Nat} (entropy : Fin B → Fin (k+2) → Nat)
    (hparity : ∀ i, entropy i ⟨k,by omega⟩%2 = (k+countUp (entropy i))%2)
    (count start : Nat) (bound : start+count ≤ B) (r : Nat)
    (hr : 2*(r+count*(k+1))+k+4 < base) :
    runFrom entropy count start bound (small (2*r)) =
      some (small (2*(r+unitsFrom entropy count start bound))) := by
  induction count generalizing start r with
  | zero => rfl
  | succ count ih =>
    rw [Nat.succ_mul count (k+1)] at hr
    have hu : units k (countUp (entropy ⟨start,by omega⟩)) ≤ k+1 :=
      (units_le _ _).trans (Nat.add_le_add_right (countUp_le _) 1)
    rw [runFrom,Numeric.SRBlock.block_eq _ r (by omega) (hparity _)]
    change runFrom entropy count (start+1) (by omega)
      (small (2*(r+units k (countUp (entropy ⟨start,by omega⟩))))) = _
    rw [ih _ _ _ (by omega)]
    apply congrArg (fun n : Nat => some (small n))
    simp only [unitsFrom,Nat.add_assoc]

def entropy {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n)
    (i : Fin B) : Fin (k+2) → Nat :=
  codeEntropy (CompletionLaw.reshape B k BinaryGenerator.cardinal (NativeCompletion.coefficients bound source) i)

theorem entropy_parity {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n)
    (i : Fin B) : entropy bound source i ⟨k,by omega⟩%2 = (k+countUp (entropy bound source i))%2 :=
  codeEntropy_parity _

def totalUnits {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n) : Nat :=
  ∑ i : Fin B, units k (countUp (entropy bound source i))

theorem totalUnits_eq {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n) :
    totalUnits bound source = unitsFrom (entropy bound source) B 0 (by omega) := by
  rw [unitsFrom_eq_sum]
  unfold totalUnits
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun j : Fin B => units k (countUp (entropy bound source j)))
    (Fin.ext (Nat.zero_add i.val).symm)

theorem totalUnits_le {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n) :
    totalUnits bound source ≤ B*(k+1) := by
  rw [totalUnits_eq]
  exact unitsFrom_le _ _ _ _

def evaluate {B k n : Nat} (bound : B*(k+1) ≤ n*2) (_horizon : 2*(B*(k+1))+k+4 < base)
    (source : EntropyVector.Words n) : Option (Model FloatFormat.binary64) :=
  runFrom (entropy bound source) B 0 (by omega) (small 0)

theorem evaluate_units {B k n : Nat} (bound : B*(k+1) ≤ n*2)
    (horizon : 2*(B*(k+1))+k+4 < base) (source : EntropyVector.Words n) :
    evaluate bound horizon source = some (small (2*totalUnits bound source)) := by
  have h0 : 2*(0+B*(k+1))+k+4 < base := by simpa only [Nat.zero_add] using horizon
  have h : evaluate bound horizon source =
      some (small (2*unitsFrom (entropy bound source) B 0 (by omega))) := by
    unfold evaluate
    simpa only [Nat.mul_zero,Nat.zero_add] using
      runFrom_eq _ (entropy_parity bound source) B 0 (by omega) 0 h0
  exact h.trans
    (congrArg (fun value : Nat => some (small (2*value))) (totalUnits_eq bound source).symm)

theorem evaluate_rat {B k n : Nat} (bound : B*(k+1) ≤ n*2)
    (horizon : 2*(B*(k+1))+k+4 < base) (source : EntropyVector.Words n) :
    (evaluate bound horizon source).bind Model.toRat? =
      some ((base : ℚ)+2*(totalUnits bound source : ℚ)) := by
  have hu := totalUnits_le bound source
  rw [evaluate_units]
  change Model.toRat? (small (2*totalUnits bound source)) = _
  rw [small_rat _ (by omega)]
  congr 1
  push_cast
  ring

def exactInputValues (B k : Nat) : List ℚ :=
  (List.replicate B ((List.replicate k (1/2 : ℚ))++[(base : ℚ),-(base : ℚ)])).flatten

theorem exactInputValues_sum (B k : Nat) : (exactInputValues B k).sum = (B : ℚ)*(k : ℚ)/2 := by
  induction B with
  | zero => simp only [exactInputValues,List.replicate_zero,List.flatten_nil,List.sum_nil,Nat.cast_zero,zero_mul,zero_div]
  | succ B ih =>
    simp only [exactInputValues,List.replicate_succ,List.flatten_cons,List.sum_append,
      List.sum_cons,List.sum_nil]
    change (List.replicate k (1/2 : ℚ)).sum+((base : ℚ)+(-(base : ℚ)+0))+
      (exactInputValues B k).sum = _
    rw [List.sum_replicate,ih,Nat.cast_add,Nat.cast_one]
    simp only [nsmul_eq_mul]
    ring

def rationalError {B k n : Nat} (bound : B*(k+1) ≤ n*2) (source : EntropyVector.Words n) : ℚ :=
  2*(totalUnits bound source : ℚ)-(B : ℚ)*(k : ℚ)/2

theorem executed_error {B k n : Nat} (bound : B*(k+1) ≤ n*2)
    (horizon : 2*(B*(k+1))+k+4 < base) (source : EntropyVector.Words n) :
    (evaluate bound horizon source).bind (fun output =>
      (Model.toRat? output).map (fun value => value-((base : ℚ)+(B : ℚ)*(k : ℚ)/2))) =
      some (rationalError bound source) := by
  have hmap : ((evaluate bound horizon source).bind Model.toRat?).map
      (fun value => value-((base : ℚ)+(B : ℚ)*(k : ℚ)/2)) =
      (evaluate bound horizon source).bind (fun output =>
        (Model.toRat? output).map (fun value => value-((base : ℚ)+(B : ℚ)*(k : ℚ)/2))) :=
    Option.map_bind
  rw [← hmap,evaluate_rat]
  simp only [Option.map_some,rationalError]
  congr 1
  ring

end Stochastic.SRGeneralInput
