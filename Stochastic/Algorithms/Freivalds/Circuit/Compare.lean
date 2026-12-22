-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.Circuit.Layout
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open WordCircuit FieldWord
open scoped Classical

def compareStep {N : Nat} (i : Fin N) : Sequence N (registerCount N) :=
  [(scratch (N := N) 7, .equal (bank 2 i) (bank 3 i)),
   (scratch (N := N) 6, .mul (scratch (N := N) 6) (scratch (N := N) 7))]

theorem compareStep_flag {N : Nat} (i : Fin N) (left right : Fin N → Field)
    (source : Fin N → UInt64) (registers : Vector UInt64 (registerCount N)) (flag : UInt64)
    (stored : registers[scratch (N := N) 6] = flag)
    (readsLeft : ∀ j, registers[bank 2 j] = encode (left j))
    (readsRight : ∀ j, registers[bank 3 j] = encode (right j)) :
    (Sequence.execute source (compareStep i) registers)[scratch (N := N) 6] =
      if left i = right i then flag else 0 := by
  simp only [Fin.getElem_fin] at stored readsLeft readsRight
  simp only [compareStep, Sequence.execute, Operation.eval, Fin.getElem_fin, Vector.getElem_set,
    Fin.val_inj, scratch_eq, ↓reduceIte, stored, readsLeft, readsRight]
  simp [encode_injective.eq_iff]

theorem compareStep_preserves {N : Nat} (i : Fin N) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) (j : Fin (registerCount N))
    (flag : j ≠ scratch (N := N) 6) (comparison : j ≠ scratch (N := N) 7) :
    (Sequence.execute source (compareStep i) registers)[j] = registers[j] := by
  simp only [compareStep, Sequence.execute, Fin.getElem_fin, Vector.getElem_set, Fin.val_inj,
    Ne.symm flag, Ne.symm comparison, ↓reduceIte]

def compareFold {N : Nat} : List (Fin N) → Sequence N (registerCount N)
  | [] => []
  | i :: tail => compareStep i ++ compareFold tail

theorem compareFold_flag {N : Nat} (indices : List (Fin N)) (left right : Fin N → Field)
    (source : Fin N → UInt64) (registers : Vector UInt64 (registerCount N)) (flag : UInt64)
    (stored : registers[scratch (N := N) 6] = flag)
    (readsLeft : ∀ j, registers[bank 2 j] = encode (left j))
    (readsRight : ∀ j, registers[bank 3 j] = encode (right j)) :
    (Sequence.execute source (compareFold indices) registers)[scratch (N := N) 6] =
      if ∀ i ∈ indices, left i = right i then flag else 0 := by
  induction indices generalizing registers flag with
  | nil => simpa [compareFold, Sequence.execute] using stored
  | cons i tail ih =>
      let next := Sequence.execute source (compareStep i) registers
      have nextStored := compareStep_flag i left right source registers flag stored readsLeft readsRight
      have nextLeft : ∀ j, next[bank 2 j] = encode (left j) := fun j =>
        (compareStep_preserves i source registers (bank 2 j) (by simp) (by simp)).trans (readsLeft j)
      have nextRight : ∀ j, next[bank 3 j] = encode (right j) := fun j =>
        (compareStep_preserves i source registers (bank 3 j) (by simp) (by simp)).trans (readsRight j)
      rw [compareFold, Sequence.execute_append,
        ih next (if left i = right i then flag else 0) nextStored nextLeft nextRight]
      by_cases head : left i = right i <;>
        by_cases remaining : ∀ j ∈ tail, left j = right j <;>
        simp [head, remaining]

theorem compareFold_work {N : Nat} (indices : List (Fin N)) :
    Sequence.work (compareFold indices) = (2*registerCount N+8)*indices.length := by
  induction indices with
  | nil => simp [compareFold, Sequence.work]
  | cons i tail ih =>
      simp only [compareFold, Sequence.work_append, compareStep, Sequence.work, Operation.work, ih,
        List.length_cons]
      ring

theorem compareFold_queries {N : Nat} (indices : List (Fin N)) :
    Sequence.queries (compareFold indices) = 0 := by
  induction indices with
  | nil => rfl
  | cons i tail ih =>
      simp only [compareFold, Sequence.queries_append, compareStep, Sequence.queries, Nat.zero_add, ih]

def compareAll (N : Nat) : Sequence N (registerCount N) := compareFold (List.finRange N)

theorem compareAll_flag {N : Nat} (left right : Fin N → Field) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) (flag : UInt64)
    (stored : registers[scratch (N := N) 6] = flag)
    (readsLeft : ∀ j, registers[bank 2 j] = encode (left j))
    (readsRight : ∀ j, registers[bank 3 j] = encode (right j)) :
    (Sequence.execute source (compareAll N) registers)[scratch (N := N) 6] =
      if left = right then flag else 0 := by
  simpa only [compareAll, List.mem_finRange, forall_true_left, funext_iff] using
    compareFold_flag (List.finRange N) left right source registers flag stored readsLeft readsRight

theorem compareAll_work (N : Nat) : Sequence.work (compareAll N) = (2*registerCount N+8)*N := by
  simp only [compareAll, compareFold_work, List.length_finRange]

theorem compareAll_queries (N : Nat) : Sequence.queries (compareAll N) = 0 :=
  compareFold_queries (List.finRange N)

end Stochastic.Freivalds.Circuit
