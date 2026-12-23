-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.Circuit.Dot
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open WordCircuit FieldWord

theorem dot_preserves {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field)
    (output : Fin R) (source : Fin W → UInt64) (registers : Vector UInt64 R) (i : Fin R)
    (ha : i ≠ layout.accumulator) (hc : i ≠ layout.coefficient)
    (hp : i ≠ layout.product) (ho : i ≠ output) :
    (Sequence.execute source (dot layout row output) registers)[i] = registers[i] := by
  have keep := dotFold_preserves layout row (List.finRange N) source
    (registers.set layout.accumulator 0) i ha hc hp
  simp only [Fin.getElem_fin] at keep
  simp only [dot, Sequence.execute_append, Sequence.execute, Operation.eval,
    Fin.getElem_fin, Vector.getElem_set, Fin.val_inj, Ne.symm ha, Ne.symm ho,
    ↓reduceIte, keep]

structure MatrixLayout (N R : Nat) extends DotLayout N R where
  output : Fin N → Fin R
  output_injective : Function.Injective output
  output_scratch : ∀ i, output i ≠ accumulator ∧ output i ≠ coefficient ∧ output i ≠ product
  output_input : ∀ i j, output i ≠ input j
  output_modulus : ∀ i, output i ≠ modulus

def matrixFold {W N R : Nat} (layout : MatrixLayout N R) (matrix : Fin N → Fin N → Field) :
    List (Fin N) → Sequence W R
  | [] => []
  | i :: tail => dot layout.toDotLayout (matrix i) (layout.output i) ++ matrixFold layout matrix tail

theorem matrixFold_preserves {W N R : Nat} (layout : MatrixLayout N R)
    (matrix : Fin N → Fin N → Field) (indices : List (Fin N)) (source : Fin W → UInt64)
    (registers : Vector UInt64 R) (i : Fin R)
    (ha : i ≠ layout.accumulator) (hc : i ≠ layout.coefficient) (hp : i ≠ layout.product)
    (outputs : ∀ j ∈ indices, i ≠ layout.output j) :
    (Sequence.execute source (matrixFold layout matrix indices) registers)[i] = registers[i] := by
  induction indices generalizing registers with
  | nil => rfl
  | cons j tail ih =>
      rw [matrixFold, Sequence.execute_append,
        ih _ (fun k hk => outputs k (List.mem_cons_of_mem j hk))]
      exact dot_preserves layout.toDotLayout (matrix j) (layout.output j) source registers i ha hc hp
        (outputs j (List.mem_cons_self))

theorem matrixFold_outputs {W N R : Nat} (layout : MatrixLayout N R)
    (matrix : Fin N → Fin N → Field) (vector : Fin N → Field) (indices : List (Fin N))
    (source : Fin W → UInt64) (registers : Vector UInt64 R)
    (reads : ∀ i, registers[layout.input i] = encode (vector i))
    (modulus : registers[layout.modulus] = UInt64.ofNat Seed64.prime)
    (nodup : indices.Nodup) :
    ∀ i ∈ indices, (Sequence.execute source (matrixFold layout matrix indices) registers)[layout.output i] =
      encode (∑ j, matrix i j * vector j) := by
  induction indices generalizing registers with
  | nil => simp
  | cons head tail ih =>
      have noHead := (List.nodup_cons.mp nodup).1
      have tailNodup := (List.nodup_cons.mp nodup).2
      let next := Sequence.execute source (dot layout.toDotLayout (matrix head) (layout.output head)) registers
      have nextReads : ∀ i, next[layout.input i] = encode (vector i) := by
        intro i
        exact (dot_preserves layout.toDotLayout (matrix head) (layout.output head) source registers
          (layout.input i) (layout.input_scratch i).1 (layout.input_scratch i).2.1
          (layout.input_scratch i).2.2 (Ne.symm (layout.output_input head i))).trans (reads i)
      have nextModulus : next[layout.modulus] = UInt64.ofNat Seed64.prime :=
        (dot_preserves layout.toDotLayout (matrix head) (layout.output head) source registers
          layout.modulus layout.modulus_accumulator layout.modulus_coefficient layout.modulus_product
          (Ne.symm (layout.output_modulus head))).trans modulus
      intro i hi
      rw [matrixFold, Sequence.execute_append]
      by_cases same : i = head
      · subst i
        have keep := matrixFold_preserves layout matrix tail source next (layout.output head)
          (layout.output_scratch head).1 (layout.output_scratch head).2.1 (layout.output_scratch head).2.2
          (fun j hj equal => noHead ((layout.output_injective equal).symm ▸ hj))
        exact keep.trans (dot_output layout.toDotLayout (matrix head) vector (layout.output head)
          source registers reads modulus)
      · exact ih next nextReads nextModulus tailNodup i ((List.mem_cons.mp hi).resolve_left same)

def matrixCode {W N R : Nat} (layout : MatrixLayout N R) (matrix : Fin N → Fin N → Field) :
    Sequence W R := matrixFold layout matrix (List.finRange N)

theorem matrixCode_output {W N R : Nat} (layout : MatrixLayout N R)
    (matrix : Fin N → Fin N → Field) (vector : Fin N → Field)
    (source : Fin W → UInt64) (registers : Vector UInt64 R)
    (reads : ∀ i, registers[layout.input i] = encode (vector i))
    (modulus : registers[layout.modulus] = UInt64.ofNat Seed64.prime) (i : Fin N) :
    (Sequence.execute source (matrixCode layout matrix) registers)[layout.output i] =
      encode (∑ j, matrix i j * vector j) :=
  matrixFold_outputs layout matrix vector (List.finRange N) source registers reads modulus
    (List.nodup_finRange N) i (List.mem_finRange i)

theorem matrixFold_work {W N R : Nat} (layout : MatrixLayout N R)
    (matrix : Fin N → Fin N → Field) (indices : List (Fin N)) :
    Sequence.work (matrixFold (W := W) layout matrix indices) =
      ((5*R+18)*N+2*R+5)*indices.length := by
  induction indices with
  | nil => simp [matrixFold, Sequence.work]
  | cons head tail ih =>
      simp only [matrixFold, Sequence.work_append, dot_work, ih, List.length_cons]
      ring

theorem matrixFold_queries {W N R : Nat} (layout : MatrixLayout N R)
    (matrix : Fin N → Fin N → Field) (indices : List (Fin N)) :
    Sequence.queries (matrixFold (W := W) layout matrix indices) = 0 := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
      simp only [matrixFold, Sequence.queries_append, dot_queries, ih, Nat.zero_add]

end Stochastic.Freivalds.Circuit
