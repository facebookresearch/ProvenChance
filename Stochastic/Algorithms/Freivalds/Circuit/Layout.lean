-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.Circuit.MatVec
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open WordCircuit FieldWord

def registerCount (N : Nat) : Nat := 4*N + 11

theorem bankPosition_lt {N : Nat} (b : Fin 4) (i : Fin N) : b.val*N+i.val < 4*N := by
  have base : (b.val+1)*N ≤ 4*N := Nat.mul_le_mul_right N b.isLt
  have inside : b.val*N+i.val < b.val*N+N := Nat.add_lt_add_left i.isLt _
  have upper : b.val*N+N ≤ 4*N := by simpa only [Nat.add_mul, Nat.one_mul] using base
  exact inside.trans_le upper

def bank {N : Nat} (b : Fin 4) (i : Fin N) : Fin (registerCount N) :=
  ⟨b.val*N+i.val, by have bound := bankPosition_lt b i; unfold registerCount; omega⟩

def scratch {N : Nat} (k : Fin 11) : Fin (registerCount N) :=
  ⟨4*N+k.val, by have bound := k.isLt; unfold registerCount; omega⟩

@[simp] theorem bank_val {N : Nat} (b : Fin 4) (i : Fin N) : (bank b i).val = b.val*N+i.val := rfl
@[simp] theorem scratch_val {N : Nat} (k : Fin 11) : (scratch (N := N) k).val = 4*N+k.val := rfl

@[simp] theorem bank_eq_same {N : Nat} (b : Fin 4) (i j : Fin N) : bank b i = bank b j ↔ i = j := by
  simp only [Fin.ext_iff, bank_val, Nat.add_left_cancel_iff]

@[simp] theorem scratch_eq {N : Nat} (i j : Fin 11) : scratch (N := N) i = scratch j ↔ i = j := by
  simp only [Fin.ext_iff, scratch_val, Nat.add_left_cancel_iff]

@[simp] theorem bank_ne_scratch {N : Nat} (b : Fin 4) (i : Fin N) (k : Fin 11) :
    bank b i ≠ scratch k := by
  intro equal
  have values := congrArg Fin.val equal
  simp only [bank_val, scratch_val] at values
  have bound := bankPosition_lt b i
  omega

@[simp] theorem scratch_ne_bank {N : Nat} (b : Fin 4) (i : Fin N) (k : Fin 11) :
    scratch k ≠ bank b i := Ne.symm (bank_ne_scratch b i k)

theorem bank_lt_bank {N : Nat} {a b : Fin 4} (before : a.val < b.val) (i j : Fin N) :
    (bank a i).val < (bank b j).val := by
  have inside : a.val*N+i.val < a.val*N+N := Nat.add_lt_add_left i.isLt _
  have order : (a.val+1)*N ≤ b.val*N := Nat.mul_le_mul_right N before
  have next : a.val*N+N ≤ b.val*N := by simpa only [Nat.add_mul, Nat.one_mul] using order
  simp only [bank_val]
  exact (inside.trans_le next).trans_le (Nat.le_add_right _ _)

theorem bank_ne_bank {N : Nat} {a b : Fin 4} (different : a ≠ b) (i j : Fin N) :
    bank a i ≠ bank b j := by
  have values : a.val ≠ b.val := fun eq => different (Fin.ext eq)
  rcases lt_or_gt_of_ne values with before | after
  · exact fun eq => (Nat.ne_of_lt (bank_lt_bank before i j)) (congrArg Fin.val eq)
  · exact fun eq => (Nat.ne_of_lt (bank_lt_bank after j i)) (congrArg Fin.val eq.symm)

def dotLayout (N : Nat) (inputBank : Fin 4) : DotLayout N (registerCount N) where
  input := bank inputBank
  accumulator := scratch 0
  coefficient := scratch 1
  product := scratch 2
  modulus := scratch 8
  accumulator_coefficient := by simp
  accumulator_product := by simp
  coefficient_product := by simp
  modulus_accumulator := by simp
  modulus_coefficient := by simp
  modulus_product := by simp
  input_scratch := fun i => ⟨bank_ne_scratch inputBank i 0,
    bank_ne_scratch inputBank i 1, bank_ne_scratch inputBank i 2⟩

def matrixLayout (N : Nat) (inputBank outputBank : Fin 4) (different : outputBank ≠ inputBank) :
    MatrixLayout N (registerCount N) where
  toDotLayout := dotLayout N inputBank
  output := bank outputBank
  output_injective := fun i j equal => (bank_eq_same outputBank i j).mp equal
  output_scratch := fun i => ⟨bank_ne_scratch outputBank i 0,
    bank_ne_scratch outputBank i 1, bank_ne_scratch outputBank i 2⟩
  output_input := fun i j => bank_ne_bank different i j
  output_modulus := fun i => bank_ne_scratch outputBank i 8

end Stochastic.Freivalds.Circuit
