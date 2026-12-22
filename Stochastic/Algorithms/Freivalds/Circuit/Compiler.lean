-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.Circuit.Products
public import Stochastic.Algorithms.Freivalds.Circuit.Compare
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open WordCircuit FieldWord
open scoped Classical Matrix

def initializeCode (N : Nat) : Sequence N (registerCount N) :=
  [(scratch (N := N) 8, .constant (UInt64.ofNat Seed64.prime)),
   (scratch (N := N) 9, .constant (UInt64.ofNat Seed64.digitSize)),
   (scratch (N := N) 6, .constant 1)]

theorem initializeCode_values {N : Nat} (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) :
    (Sequence.execute source (initializeCode N) registers)[scratch (N := N) 8] =
        UInt64.ofNat Seed64.prime ∧
    (Sequence.execute source (initializeCode N) registers)[scratch (N := N) 9] =
        UInt64.ofNat Seed64.digitSize ∧
    (Sequence.execute source (initializeCode N) registers)[scratch (N := N) 6] = 1 := by
  simp [initializeCode, Sequence.execute, Operation.eval, Fin.getElem_fin]

theorem initializeCode_work (N : Nat) : Sequence.work (initializeCode N) = 3*registerCount N+6 := by
  simp only [initializeCode, Sequence.work, Operation.work]
  omega

theorem initializeCode_queries (N : Nat) : Sequence.queries (initializeCode N) = 0 := by
  simp only [initializeCode, Sequence.queries, Nat.zero_add]

def bodyCode {N : Nat} (A B C : MatrixN Seed64.prime N) : Sequence N (registerCount N) :=
  initializeCode N ++ decodeAll N ++ productsCode A B C ++ compareAll N

theorem bodyCode_flag {N : Nat} (A B C : MatrixN Seed64.prime N)
    (source : Fin N → UInt64) (registers : Vector UInt64 (registerCount N)) :
    (Sequence.execute source (bodyCode A B C) registers)[scratch (N := N) 6] =
      if (∀ i, admissible (source i)) ∧
        A *ᵥ (B *ᵥ decodedVector source) = C *ᵥ decodedVector source then 1 else 0 := by
  let initialized := Sequence.execute source (initializeCode N) registers
  obtain ⟨initialModulus, initialRadix, initialFlag⟩ := initializeCode_values source registers
  let decoded := Sequence.execute source (decodeAll N) initialized
  have decodedReads : ∀ i, decoded[bank 0 i] = encode (decodedVector source i) :=
    decodeAll_digits source initialized initialModulus initialRadix
  have decodedFlag := decodeAll_flag source initialized 1 initialModulus initialRadix initialFlag
  have decodedModulus : decoded[scratch (N := N) 8] = UInt64.ofNat Seed64.prime := by
    have keep := decodeFold_preserves (List.finRange N) source initialized (scratch (N := N) 8)
      (fun i _ => scratch_ne_bank 0 i 8) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    exact keep.trans initialModulus
  let multiplied := Sequence.execute source (productsCode A B C) decoded
  obtain ⟨left, right⟩ := productsCode_vectors A B C (decodedVector source) source decoded
    decodedReads decodedModulus
  have multipliedFlag := (productsCode_flag A B C source decoded).trans decodedFlag
  have result := compareAll_flag (A *ᵥ (B *ᵥ decodedVector source)) (C *ᵥ decodedVector source)
    source multiplied (if ∀ i, admissible (source i) then 1 else 0) multipliedFlag left right
  have executed : Sequence.execute source (bodyCode A B C) registers =
      Sequence.execute source (compareAll N) multiplied := by
    simp only [bodyCode, Sequence.execute_append]
    rfl
  calc
    (Sequence.execute source (bodyCode A B C) registers)[scratch (N := N) 6] =
        (Sequence.execute source (compareAll N) multiplied)[scratch (N := N) 6] :=
      congrArg (fun values => values[scratch (N := N) 6]) executed
    _ = if A *ᵥ (B *ᵥ decodedVector source) = C *ᵥ decodedVector source then
        (if ∀ i, admissible (source i) then 1 else 0) else 0 := result
    _ = if (∀ i, admissible (source i)) ∧
        A *ᵥ (B *ᵥ decodedVector source) = C *ᵥ decodedVector source then 1 else 0 := by
      by_cases accepted : ∀ i, admissible (source i) <;>
        by_cases equal : A *ᵥ (B *ᵥ decodedVector source) = C *ᵥ decodedVector source <;>
        simp_all

def compile {N : Nat} (A B C : MatrixN Seed64.prime N) : Code N (registerCount N) :=
  Sequence.compile (bodyCode A B C) (.halt (scratch (N := N) 6))

def failure (output : Option Bool) : Bool := decide (output = some true)

theorem compile_run {N : Nat} (A B C : MatrixN Seed64.prime N) (source : Fin N → UInt64) :
    (compile A B C).run source = failure (seededCheck A B C source) := by
  have event : seededCheck A B C source = some true ↔
      (∀ i, admissible (source i)) ∧
        A *ᵥ (B *ᵥ decodedVector source) = C *ᵥ decodedVector source := by
    rw [seededCheck_some_true_iff, check_eq, decide_eq_true_eq]
  rw [compile, Code.run, Sequence.compile_execute]
  simp only [Code.execute, bodyCode_flag]
  simp only [failure, event]
  by_cases accepted : (∀ i, admissible (source i)) ∧
      A *ᵥ (B *ᵥ decodedVector source) = C *ᵥ decodedVector source
  · rw [ite_eq_left accepted, decide_eq_true accepted]
    rfl
  · rw [ite_eq_right accepted, decide_eq_false accepted]
    rfl

theorem bodyCode_work {N : Nat} (A B C : MatrixN Seed64.prime N) :
    Sequence.work (bodyCode A B C) =
      (15*registerCount N+54)*N^2 + (31*registerCount N+102)*N + 3*registerCount N+6 := by
  simp only [bodyCode, Sequence.work_append, initializeCode_work, decodeAll_work,
    productsCode_work, compareAll_work]
  ring

theorem bodyCode_queries {N : Nat} (A B C : MatrixN Seed64.prime N) :
    Sequence.queries (bodyCode A B C) = N := by
  simp only [bodyCode, Sequence.queries_append, initializeCode_queries, decodeAll_queries,
    productsCode_queries, compareAll_queries, Nat.zero_add, Nat.add_zero]

theorem compile_work {N : Nat} (A B C : MatrixN Seed64.prime N) :
    (compile A B C).work =
      (15*registerCount N+54)*N^2 + (31*registerCount N+102)*N + 3*registerCount N+8 := by
  simp only [compile, Sequence.compile_work, bodyCode_work, Code.work]

/-- Includes input delivery and full register copies, rather than assuming an
arbitrary Boolean matrix checker costs one instruction. -/
theorem compile_cost {N : Nat} (A B C : MatrixN Seed64.prime N) :
    (compile A B C).cost = 60*N^3+343*N^2+460*N+52 := by
  rw [Code.cost, compile_work]
  simp only [registerCount]
  ring

end Stochastic.Freivalds.Circuit
