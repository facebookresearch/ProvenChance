-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.Circuit.DecodeLoop
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open WordCircuit FieldWord
open scoped BigOperators Matrix

theorem matrixCode_preserves {W N R : Nat} (layout : MatrixLayout N R)
    (matrix : Fin N → Fin N → Field) (source : Fin W → UInt64)
    (registers : Vector UInt64 R) (i : Fin R)
    (ha : i ≠ layout.accumulator) (hc : i ≠ layout.coefficient) (hp : i ≠ layout.product)
    (outputs : ∀ j, i ≠ layout.output j) :
    (Sequence.execute source (matrixCode layout matrix) registers)[i] = registers[i] :=
  matrixFold_preserves layout matrix (List.finRange N) source registers i ha hc hp
    (fun j _ => outputs j)

def multiplyCode {N : Nat} (matrix : MatrixN Seed64.prime N) (input output : Fin 4)
    (different : output ≠ input) : Sequence N (registerCount N) :=
  matrixCode (matrixLayout N input output different) matrix

theorem multiplyCode_output {N : Nat} (matrix : MatrixN Seed64.prime N)
    (input output : Fin 4) (different : output ≠ input) (vector : Fin N → Field)
    (source : Fin N → UInt64) (registers : Vector UInt64 (registerCount N))
    (reads : ∀ i, registers[bank input i] = encode (vector i))
    (modulus : registers[scratch (N := N) 8] = UInt64.ofNat Seed64.prime) (i : Fin N) :
    (Sequence.execute source (multiplyCode matrix input output different) registers)[bank output i] =
      encode ((matrix *ᵥ vector) i) :=
  matrixCode_output (matrixLayout N input output different) matrix vector source registers reads modulus i

theorem multiplyCode_bank {N : Nat} (matrix : MatrixN Seed64.prime N)
    (input output : Fin 4) (different : output ≠ input) (other : Fin 4) (retained : other ≠ output)
    (source : Fin N → UInt64) (registers : Vector UInt64 (registerCount N)) (i : Fin N) :
    (Sequence.execute source (multiplyCode matrix input output different) registers)[bank other i] =
      registers[bank other i] :=
  matrixCode_preserves (matrixLayout N input output different) matrix source registers (bank other i)
    (bank_ne_scratch other i 0) (bank_ne_scratch other i 1) (bank_ne_scratch other i 2)
    (fun j => bank_ne_bank retained i j)

theorem multiplyCode_scratch {N : Nat} (matrix : MatrixN Seed64.prime N)
    (input output : Fin 4) (different : output ≠ input) (k : Fin 11)
    (ha : k ≠ 0) (hc : k ≠ 1) (hp : k ≠ 2)
    (source : Fin N → UInt64) (registers : Vector UInt64 (registerCount N)) :
    (Sequence.execute source (multiplyCode matrix input output different) registers)[scratch (N := N) k] =
      registers[scratch (N := N) k] :=
  matrixCode_preserves (matrixLayout N input output different) matrix source registers (scratch (N := N) k)
    (fun eq => ha ((scratch_eq k 0).mp eq))
    (fun eq => hc ((scratch_eq k 1).mp eq))
    (fun eq => hp ((scratch_eq k 2).mp eq))
    (fun j => scratch_ne_bank output j k)

theorem multiplyCode_work {N : Nat} (matrix : MatrixN Seed64.prime N)
    (input output : Fin 4) (different : output ≠ input) :
    Sequence.work (multiplyCode matrix input output different) =
      ((5*registerCount N+18)*N+2*registerCount N+5)*N := by
  change Sequence.work (matrixFold (W := N) (matrixLayout N input output different) matrix
    (List.finRange N)) = _
  simpa only [List.length_finRange] using
    (matrixFold_work (W := N) (matrixLayout N input output different) matrix (List.finRange N))

theorem multiplyCode_queries {N : Nat} (matrix : MatrixN Seed64.prime N)
    (input output : Fin 4) (different : output ≠ input) :
    Sequence.queries (multiplyCode matrix input output different) = 0 :=
  matrixFold_queries (matrixLayout N input output different) matrix (List.finRange N)

def productsCode {N : Nat} (A B C : MatrixN Seed64.prime N) : Sequence N (registerCount N) :=
  multiplyCode B 0 1 (by decide) ++ multiplyCode A 1 2 (by decide) ++ multiplyCode C 0 3 (by decide)

theorem productsCode_vectors {N : Nat} (A B C : MatrixN Seed64.prime N) (vector : Fin N → Field)
    (source : Fin N → UInt64) (registers : Vector UInt64 (registerCount N))
    (reads : ∀ i, registers[bank 0 i] = encode (vector i))
    (modulus : registers[scratch (N := N) 8] = UInt64.ofNat Seed64.prime) :
    (∀ i, (Sequence.execute source (productsCode A B C) registers)[bank 2 i] =
      encode ((A *ᵥ (B *ᵥ vector)) i)) ∧
    (∀ i, (Sequence.execute source (productsCode A B C) registers)[bank 3 i] =
      encode ((C *ᵥ vector) i)) := by
  let afterB := Sequence.execute source (multiplyCode B 0 1 (by decide)) registers
  let afterA := Sequence.execute source (multiplyCode A 1 2 (by decide)) afterB
  have modB : afterB[scratch (N := N) 8] = UInt64.ofNat Seed64.prime :=
    (multiplyCode_scratch B 0 1 (by decide) 8 (by decide) (by decide) (by decide) source registers).trans modulus
  have modA : afterA[scratch (N := N) 8] = UInt64.ofNat Seed64.prime :=
    (multiplyCode_scratch A 1 2 (by decide) 8 (by decide) (by decide) (by decide) source afterB).trans modB
  have readsB : ∀ i, afterB[bank 1 i] = encode ((B *ᵥ vector) i) :=
    multiplyCode_output B 0 1 (by decide) vector source registers reads modulus
  have retainedB : ∀ i, afterB[bank 0 i] = encode (vector i) := fun i =>
    (multiplyCode_bank B 0 1 (by decide) 0 (by decide) source registers i).trans (reads i)
  have retainedA : ∀ i, afterA[bank 0 i] = encode (vector i) := fun i =>
    (multiplyCode_bank A 1 2 (by decide) 0 (by decide) source afterB i).trans (retainedB i)
  constructor
  · intro i
    simp only [productsCode, Sequence.execute_append]
    exact (multiplyCode_bank C 0 3 (by decide) 2 (by decide) source afterA i).trans
      (multiplyCode_output A 1 2 (by decide) (B *ᵥ vector) source afterB readsB modB i)
  · intro i
    simp only [productsCode, Sequence.execute_append]
    exact multiplyCode_output C 0 3 (by decide) vector source afterA retainedA modA i

theorem productsCode_flag {N : Nat} (A B C : MatrixN Seed64.prime N)
    (source : Fin N → UInt64) (registers : Vector UInt64 (registerCount N)) :
    (Sequence.execute source (productsCode A B C) registers)[scratch (N := N) 6] =
      registers[scratch (N := N) 6] := by
  simp only [productsCode, Sequence.execute_append,
    multiplyCode_scratch C 0 3 (by decide) 6 (by decide) (by decide) (by decide),
    multiplyCode_scratch A 1 2 (by decide) 6 (by decide) (by decide) (by decide),
    multiplyCode_scratch B 0 1 (by decide) 6 (by decide) (by decide) (by decide)]

theorem productsCode_work {N : Nat} (A B C : MatrixN Seed64.prime N) :
    Sequence.work (productsCode A B C) =
      3*((5*registerCount N+18)*N+2*registerCount N+5)*N := by
  simp only [productsCode, Sequence.work_append, multiplyCode_work]
  ring

theorem productsCode_queries {N : Nat} (A B C : MatrixN Seed64.prime N) :
    Sequence.queries (productsCode A B C) = 0 := by
  simp only [productsCode, Sequence.queries_append, multiplyCode_queries, Nat.zero_add]

end Stochastic.Freivalds.Circuit
