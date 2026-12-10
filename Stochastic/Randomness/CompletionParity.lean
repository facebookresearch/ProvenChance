-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.NativeCompletion
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! The least significant bit of the executed XOR completion is the parity
of the original word bits. This is a theorem about the native word operation. -/

namespace Stochastic.NativeCompletion

open BinaryField
open scoped BigOperators

theorem foldXor_parity (words : List Word) (initial : Word) :
    (words.foldl (fun acc word => acc ^^^ word) initial).toNat%2 =
      (initial.toNat%2+(words.map (fun word => word.toNat%2)).sum)%2 := by
  induction words generalizing initial with
  | nil => simp only [List.foldl_nil,List.map_nil,List.sum_nil,Nat.add_zero,Nat.mod_mod]
  | cons word words ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih,BitVec.toNat_xor,Nat.xor_mod_two_eq]
    omega

theorem xorSum_parity {k : Nat} (values : Fin k → Fin BinaryGenerator.cardinal) :
    (xorSum values).val%2 = (∑ i : Fin k, (values i).val%2)%2 := by
  unfold xorSum
  change ((List.ofFn (fun i => BitVec.ofFin (values i))).foldl
    (fun acc word => acc ^^^ word) (0#32)).toNat%2 = _
  rw [foldXor_parity]
  simp only [BitVec.toNat_ofNat,Nat.zero_mod,Nat.zero_add]
  have hs : ((List.ofFn (fun i : Fin k => BitVec.ofFin (values i))).map
      (fun word => word.toNat%2)).sum = ∑ i : Fin k, (values i).val%2 := by
    induction k with
    | zero => simp only [List.ofFn_zero,List.map_nil,List.sum_nil,Fin.sum_univ_zero]
    | succ k ih =>
      simp only [List.ofFn_succ,List.map_cons,List.sum_cons,Fin.sum_univ_succ,
        BitVec.toNat_ofFin,ih]
  rw [hs]

end Stochastic.NativeCompletion
