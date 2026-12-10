-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.SRBlock
public import Stochastic.Randomness.CompletionParity

@[expose] public section

/-! Counting and parity identities for actual XOR-completed SR blocks. -/

namespace Stochastic.Numeric.SRBlock

open SRIEEE SRFixedInput
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem upCount_eq_sum {k : Nat} (entropy : Fin k → Nat)
    (count start : Nat) (bound : start+count ≤ k) :
    upCount entropy count start bound =
      ∑ i : Fin count, up (entropy ⟨start+i.val,by have hi := i.isLt; omega⟩) := by
  induction count generalizing start with
  | zero => simp only [upCount,Fin.sum_univ_zero]
  | succ count ih =>
    rw [upCount,ih,Fin.sum_univ_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

theorem countUp_eq_sum {k : Nat} (entropy : Fin (k+2) → Nat) :
    countUp entropy = ∑ i : Fin k, up (prefixEntropy entropy i) := by
  unfold countUp
  rw [upCount_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun j : Fin k => up (prefixEntropy entropy j))
    (Fin.ext (Nat.zero_add i.val))

def codeEntropy {k : Nat} (values : Fin (k+1) → Fin BinaryGenerator.cardinal)
    (i : Fin (k+2)) : Nat := (NativeCompletion.code values i).val

theorem codeEntropy_prefix {k : Nat} (values : Fin (k+1) → Fin BinaryGenerator.cardinal)
    (i : Fin k) : prefixEntropy (codeEntropy values) i = (values i.castSucc).val := by
  simp only [prefixEntropy,codeEntropy,NativeCompletion.code,i.isLt,↓reduceDIte]
  rfl

theorem codeEntropy_count {k : Nat} (values : Fin (k+1) → Fin BinaryGenerator.cardinal) :
    countUp (codeEntropy values) = ∑ i : Fin k, up (values i.castSucc).val := by
  rw [countUp_eq_sum]
  simp only [codeEntropy_prefix]

theorem codeEntropy_parity {k : Nat} (values : Fin (k+1) → Fin BinaryGenerator.cardinal) :
    codeEntropy values ⟨k,by omega⟩%2 = (k+countUp (codeEntropy values))%2 := by
  have hc : countUp (codeEntropy values)+
      (∑ i : Fin k, (values i.castSucc).val%2) = k := by
    rw [codeEntropy_count,← Finset.sum_add_distrib]
    simp only [up_complement,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,Nat.mul_one]
  simp only [codeEntropy,NativeCompletion.code,Nat.lt_irrefl,↓reduceDIte,↓reduceIte]
  rw [NativeCompletion.xorSum_parity]
  omega

theorem units_bound (k count : Nat) (hc : count ≤ k) : 2*units k count ≤ k+1 := by
  rw [double_units]
  have hp := Nat.mod_lt count (by decide : 0 < 2)
  split_ifs <;> omega

def biasSign (k : Nat) : Int := if k%2 = 0 then -1 else 1

theorem double_units_cast (k count : Nat) :
    2*(units k count : ℝ) = (count : ℝ)+(biasSign k : ℝ)*(count%2 : Nat) := by
  have h := congrArg (fun n : Nat => (n : ℝ)) (double_units k count)
  have hp : count%2 ≤ count := Nat.mod_le _ _
  by_cases hk : k%2 = 0
  · simpa only [hk,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hp,
      biasSign,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using h
  · simpa only [hk,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,
      biasSign,Int.cast_one,one_mul] using h

end Stochastic.Numeric.SRBlock
