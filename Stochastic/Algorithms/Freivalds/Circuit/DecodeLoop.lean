-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.Circuit.Decode
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open WordCircuit FieldWord
open scoped Classical

def decodeFold {N : Nat} : List (Fin N) → Sequence N (registerCount N)
  | [] => []
  | i :: tail => decodeCode i ++ decodeFold tail

theorem decodeFold_preserves {N : Nat} (indices : List (Fin N)) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) (j : Fin (registerCount N))
    (digits : ∀ i ∈ indices, j ≠ bank 0 i) (coefficient : j ≠ scratch (N := N) 1)
    (mixed : j ≠ scratch (N := N) 4) (temporary : j ≠ scratch (N := N) 5)
    (flag : j ≠ scratch (N := N) 6) (comparison : j ≠ scratch (N := N) 7)
    (shift : j ≠ scratch (N := N) 10) :
    (Sequence.execute source (decodeFold indices) registers)[j] = registers[j] := by
  induction indices generalizing registers with
  | nil => rfl
  | cons i tail ih =>
      rw [decodeFold, Sequence.execute_append,
        ih _ (fun k hk => digits k (List.mem_cons_of_mem i hk))]
      exact decodeCode_preserves i source registers j (digits i List.mem_cons_self)
        coefficient mixed temporary flag comparison shift

theorem decodeCode_modulus {N : Nat} (i : Fin N) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) :
    (Sequence.execute source (decodeCode i) registers)[scratch (N := N) 8] =
      registers[scratch (N := N) 8] :=
  decodeCode_preserves i source registers _ (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)

theorem decodeCode_radix {N : Nat} (i : Fin N) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) :
    (Sequence.execute source (decodeCode i) registers)[scratch (N := N) 9] =
      registers[scratch (N := N) 9] :=
  decodeCode_preserves i source registers _ (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)

theorem decodeFold_flag {N : Nat} (indices : List (Fin N)) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) (flag : UInt64)
    (modulus : registers[scratch (N := N) 8] = UInt64.ofNat Seed64.prime)
    (radix : registers[scratch (N := N) 9] = UInt64.ofNat Seed64.digitSize)
    (previous : registers[scratch (N := N) 6] = flag) :
    (Sequence.execute source (decodeFold indices) registers)[scratch (N := N) 6] =
      if ∀ i ∈ indices, admissible (source i) then flag else 0 := by
  induction indices generalizing registers flag with
  | nil => simpa [decodeFold, Sequence.execute] using previous
  | cons i tail ih =>
      let next := Sequence.execute source (decodeCode i) registers
      have nextModulus := (decodeCode_modulus i source registers).trans modulus
      have nextRadix := (decodeCode_radix i source registers).trans radix
      have nextPrevious := decodeCode_flag i source registers flag modulus radix previous
      rw [decodeFold, Sequence.execute_append,
        ih next (if admissible (source i) then flag else 0) nextModulus nextRadix nextPrevious]
      by_cases head : admissible (source i) <;>
        by_cases remaining : ∀ j ∈ tail, admissible (source j) <;>
        simp [head, remaining]

theorem decodeFold_digits {N : Nat} (indices : List (Fin N)) (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N))
    (modulus : registers[scratch (N := N) 8] = UInt64.ofNat Seed64.prime)
    (radix : registers[scratch (N := N) 9] = UInt64.ofNat Seed64.digitSize)
    (nodup : indices.Nodup) :
    ∀ i ∈ indices, (Sequence.execute source (decodeFold indices) registers)[bank 0 i] =
      encode (decodedVector source i) := by
  induction indices generalizing registers with
  | nil => simp
  | cons head tail ih =>
      have noHead := (List.nodup_cons.mp nodup).1
      have tailNodup := (List.nodup_cons.mp nodup).2
      let next := Sequence.execute source (decodeCode head) registers
      have nextModulus := (decodeCode_modulus head source registers).trans modulus
      have nextRadix := (decodeCode_radix head source registers).trans radix
      intro i hi
      rw [decodeFold, Sequence.execute_append]
      by_cases same : i = head
      · subst i
        have keep := decodeFold_preserves tail source next (bank 0 head)
          (fun j hj equal => noHead (((bank_eq_same 0 head j).mp equal).symm ▸ hj))
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        exact keep.trans (decodeCode_digit head source registers modulus radix)
      · exact ih next nextModulus nextRadix tailNodup i ((List.mem_cons.mp hi).resolve_left same)

theorem decodeFold_work {N : Nat} (indices : List (Fin N)) :
    Sequence.work (decodeFold indices) = (23*registerCount N+79)*indices.length := by
  induction indices with
  | nil => simp [decodeFold, Sequence.work]
  | cons i tail ih =>
      simp only [decodeFold, Sequence.work_append, decodeCode_work, ih, List.length_cons]
      ring

theorem decodeFold_queries {N : Nat} (indices : List (Fin N)) :
    Sequence.queries (decodeFold indices) = indices.length := by
  induction indices with
  | nil => rfl
  | cons i tail ih =>
      simp only [decodeFold, Sequence.queries_append, decodeCode_queries, ih, List.length_cons]
      omega

def decodeAll (N : Nat) : Sequence N (registerCount N) := decodeFold (List.finRange N)

theorem decodeAll_digits {N : Nat} (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N))
    (modulus : registers[scratch (N := N) 8] = UInt64.ofNat Seed64.prime)
    (radix : registers[scratch (N := N) 9] = UInt64.ofNat Seed64.digitSize) (i : Fin N) :
    (Sequence.execute source (decodeAll N) registers)[bank 0 i] = encode (decodedVector source i) :=
  decodeFold_digits _ source registers modulus radix (List.nodup_finRange N) i (List.mem_finRange i)

theorem decodeAll_flag {N : Nat} (source : Fin N → UInt64)
    (registers : Vector UInt64 (registerCount N)) (flag : UInt64)
    (modulus : registers[scratch (N := N) 8] = UInt64.ofNat Seed64.prime)
    (radix : registers[scratch (N := N) 9] = UInt64.ofNat Seed64.digitSize)
    (previous : registers[scratch (N := N) 6] = flag) :
    (Sequence.execute source (decodeAll N) registers)[scratch (N := N) 6] =
      if ∀ i, admissible (source i) then flag else 0 := by
  simpa only [decodeAll, List.mem_finRange, forall_true_left] using
    decodeFold_flag (List.finRange N) source registers flag modulus radix previous

theorem decodeAll_work (N : Nat) : Sequence.work (decodeAll N) = (23*registerCount N+79)*N := by
  simp only [decodeAll, decodeFold_work, List.length_finRange]

theorem decodeAll_queries (N : Nat) : Sequence.queries (decodeAll N) = N := by
  simp only [decodeAll, decodeFold_queries, List.length_finRange]

end Stochastic.Freivalds.Circuit
