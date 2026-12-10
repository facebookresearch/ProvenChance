-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.SRBlockCount

@[expose] public section

/-! A deterministic identity for XOR-driven SR blocks. Subtracting the
alternating bias leaves a linear sum of the active word bits. Statistical
applications must separately establish the required bit marginals. -/

namespace Stochastic.Numeric.SRBlock

open SRFixedInput
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def prefixBitCount {k : Nat} (entropy : Fin (k+2) → Nat) : Nat :=
  ∑ i : Fin k, prefixEntropy entropy i%2

def activeBitCount {k : Nat} (entropy : Fin (k+2) → Nat) : Nat :=
  prefixBitCount entropy+entropy ⟨k,by omega⟩%2

theorem countUp_complement {k : Nat} (entropy : Fin (k+2) → Nat) :
    countUp entropy+prefixBitCount entropy = k := by
  rw [countUp_eq_sum]
  unfold prefixBitCount
  rw [← Finset.sum_add_distrib]
  simp only [up_complement,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one]

theorem centered_units_linear {k : Nat} (entropy : Fin (k+2) → Nat)
    (hparity : entropy ⟨k,by omega⟩%2 = (k+countUp entropy)%2) :
    2*(units k (countUp entropy) : ℝ)-((k : ℝ)+(biasSign k : ℝ))/2 =
      ((k : ℝ)+1)/2-(activeBitCount entropy : ℝ) := by
  have hc : (countUp entropy : ℝ)+(prefixBitCount entropy : ℝ) = (k : ℝ) := by
    exact_mod_cast countUp_complement entropy
  have hu := double_units_cast k (countUp entropy)
  have hp := Nat.mod_lt (countUp entropy) (by decide : 0 < 2)
  have ha : (activeBitCount entropy : ℝ) =
      (prefixBitCount entropy : ℝ)+((entropy ⟨k,by omega⟩%2 : Nat) : ℝ) := by
    simp only [activeBitCount,Nat.cast_add]
  by_cases hk : k%2 = 0
  · have he : entropy ⟨k,by omega⟩%2 = countUp entropy%2 := by
      rw [hparity,Nat.add_mod,hk,Nat.zero_add,Nat.mod_mod]
    have her := congrArg (fun n : Nat => (n : ℝ)) he
    simp only [biasSign,hk,↓reduceIte,Int.cast_neg,Int.cast_one,neg_one_mul] at hu ⊢
    linarith
  · have hk1 : k%2 = 1 := by have h := Nat.mod_lt k (by decide : 0 < 2); omega
    have he : countUp entropy%2+entropy ⟨k,by omega⟩%2 = 1 := by
      rw [hparity,Nat.add_mod,hk1]
      omega
    have her : ((countUp entropy%2 : Nat) : ℝ)+((entropy ⟨k,by omega⟩%2 : Nat) : ℝ) = 1 := by
      exact_mod_cast he
    simp only [biasSign,hk,↓reduceIte,Int.cast_one,one_mul] at hu ⊢
    linarith

end Stochastic.Numeric.SRBlock
