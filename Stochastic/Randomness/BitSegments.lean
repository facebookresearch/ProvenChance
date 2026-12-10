-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BitSequence

@[expose] public section

namespace Stochastic.EntropyBits

def firstBits {n m : Nat} (bits : Fin (n+m) → Bool) : Fin n → Bool :=
  fun i => bits (i.castAdd m)

def remainingBits {n m : Nat} (bits : Fin (n+m) → Bool) : Fin m → Bool :=
  fun i => bits (Fin.natAdd n i)

theorem ofFnBE_split {n m : Nat} (bits : Fin (n+m) → Bool) :
    BitVec.ofFnBE bits = BitVec.ofFnBE (firstBits bits) ++ BitVec.ofFnBE (remainingBits bits) := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [BitVec.getMsbD_ofFnBE, dite_eq_left hi, BitVec.getMsbD_append]
  by_cases hin : i < n
  · rw [ite_eq_right (Nat.not_le_of_gt hin), BitVec.getMsbD_ofFnBE, dite_eq_left hin]
    rfl
  · have hni : n ≤ i := Nat.le_of_not_gt hin
    have him : i-n < m := by omega
    rw [ite_eq_left hni, BitVec.getMsbD_ofFnBE, dite_eq_left him]
    unfold remainingBits
    apply congrArg bits
    apply Fin.ext
    simp only [Fin.val_natAdd]
    omega

theorem number_split {n m : Nat} (bits : Fin (n+m) → Bool) :
    number bits = number (firstBits bits)*2^m+number (remainingBits bits) := by
  rw [number, ofFnBE_split, BitVec.toNat_append_eq_mul_add]
  rfl

theorem number_first_bounds {n m : Nat} (bits : Fin (n+m) → Bool) :
    number (firstBits bits)*2^m ≤ number bits ∧
      number bits < (number (firstBits bits)+1)*2^m := by
  have h := number_lt (remainingBits bits)
  rw [number_split]
  constructor
  · omega
  · nlinarith

end Stochastic.EntropyBits
