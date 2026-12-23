-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Algorithms.Freivalds.FieldWord
public import Stochastic.Randomness.WordCircuit.Sequence
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

namespace Stochastic.Freivalds.Circuit
open WordCircuit FieldWord

structure DotLayout (N R : Nat) where
  input : Fin N → Fin R
  accumulator : Fin R
  coefficient : Fin R
  product : Fin R
  modulus : Fin R
  accumulator_coefficient : accumulator ≠ coefficient
  accumulator_product : accumulator ≠ product
  coefficient_product : coefficient ≠ product
  modulus_accumulator : modulus ≠ accumulator
  modulus_coefficient : modulus ≠ coefficient
  modulus_product : modulus ≠ product
  input_scratch : ∀ j, input j ≠ accumulator ∧ input j ≠ coefficient ∧ input j ≠ product

def dotStep {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field)
    (j : Fin N) : Sequence W R :=
  [(layout.coefficient, .constant (encode (row j))),
   (layout.product, .mul layout.coefficient (layout.input j)),
   (layout.product, .mod layout.product layout.modulus),
   (layout.accumulator, .add layout.accumulator layout.product),
   (layout.accumulator, .mod layout.accumulator layout.modulus)]

theorem dotStep_preserves {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field)
    (j : Fin N) (source : Fin W → UInt64) (registers : Vector UInt64 R) (i : Fin R)
    (ha : i ≠ layout.accumulator) (hc : i ≠ layout.coefficient) (hp : i ≠ layout.product) :
    (Sequence.execute source (dotStep layout row j) registers)[i] = registers[i] := by
  simp only [dotStep, Sequence.execute, Fin.getElem_fin, Vector.getElem_set, Fin.val_inj,
    Ne.symm ha, Ne.symm hc, Ne.symm hp, ↓reduceIte]

theorem dotStep_accumulator {W N R : Nat} (layout : DotLayout N R) (row vector : Fin N → Field)
    (j : Fin N) (source : Fin W → UInt64) (registers : Vector UInt64 R) (prefixSum : Field)
    (stored : registers[layout.accumulator] = encode prefixSum)
    (reads : ∀ i, registers[layout.input i] = encode (vector i))
    (modulus : registers[layout.modulus] = UInt64.ofNat Seed64.prime) :
    (Sequence.execute source (dotStep layout row j) registers)[layout.accumulator] =
      encode (prefixSum + row j * vector j) := by
  simp only [Fin.getElem_fin] at stored reads modulus
  have inputCoefficient := (layout.input_scratch j).2.1
  have modulusCoefficient := layout.modulus_coefficient
  have modulusProduct := layout.modulus_product
  have modulusAccumulator := layout.modulus_accumulator
  have accumulatorCoefficient := layout.accumulator_coefficient
  have accumulatorProduct := layout.accumulator_product
  simp only [dotStep, Sequence.execute, Operation.eval, Fin.getElem_fin, Vector.getElem_set, Fin.val_inj,
    Ne.symm inputCoefficient, Ne.symm modulusCoefficient, Ne.symm modulusProduct, Ne.symm modulusAccumulator,
    Ne.symm accumulatorCoefficient, Ne.symm accumulatorProduct,
    ↓reduceIte, reads, stored, modulus, encode_mul, encode_add]

def dotFold {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field) :
    List (Fin N) → Sequence W R
  | [] => []
  | j :: tail => dotStep layout row j ++ dotFold layout row tail

theorem dotFold_preserves {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field)
    (indices : List (Fin N)) (source : Fin W → UInt64) (registers : Vector UInt64 R) (i : Fin R)
    (ha : i ≠ layout.accumulator) (hc : i ≠ layout.coefficient) (hp : i ≠ layout.product) :
    (Sequence.execute source (dotFold layout row indices) registers)[i] = registers[i] := by
  induction indices generalizing registers with
  | nil => rfl
  | cons j tail ih =>
      rw [dotFold, Sequence.execute_append, ih]
      exact dotStep_preserves layout row j source registers i ha hc hp

theorem dotFold_accumulator {W N R : Nat} (layout : DotLayout N R) (row vector : Fin N → Field)
    (indices : List (Fin N)) (source : Fin W → UInt64) (registers : Vector UInt64 R) (prefixSum : Field)
    (stored : registers[layout.accumulator] = encode prefixSum)
    (reads : ∀ i, registers[layout.input i] = encode (vector i))
    (modulus : registers[layout.modulus] = UInt64.ofNat Seed64.prime) :
    (Sequence.execute source (dotFold layout row indices) registers)[layout.accumulator] =
      encode (prefixSum + (indices.map (fun j => row j * vector j)).sum) := by
  induction indices generalizing registers prefixSum with
  | nil => simpa only [dotFold, Sequence.execute, List.map_nil, List.sum_nil, add_zero] using stored
  | cons j tail ih =>
      rw [dotFold, Sequence.execute_append]
      have nextStored := dotStep_accumulator layout row vector j source registers prefixSum stored reads modulus
      have nextReads : ∀ i, (Sequence.execute source (dotStep layout row j) registers)[layout.input i] =
          encode (vector i) := by
        intro i
        exact (dotStep_preserves layout row j source registers (layout.input i)
          (layout.input_scratch i).1 (layout.input_scratch i).2.1 (layout.input_scratch i).2.2).trans (reads i)
      have nextModulus : (Sequence.execute source (dotStep layout row j) registers)[layout.modulus] =
          UInt64.ofNat Seed64.prime :=
        (dotStep_preserves layout row j source registers layout.modulus layout.modulus_accumulator
          layout.modulus_coefficient layout.modulus_product).trans modulus
      simpa only [List.map_cons, List.sum_cons, add_assoc] using
        ih _ (prefixSum + row j * vector j) nextStored nextReads nextModulus

def dot {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field) (output : Fin R) :
    Sequence W R :=
  [(layout.accumulator, .constant 0)] ++ dotFold layout row (List.finRange N) ++
    [(output, .copy layout.accumulator)]

theorem dot_output {W N R : Nat} (layout : DotLayout N R) (row vector : Fin N → Field)
    (output : Fin R) (source : Fin W → UInt64) (registers : Vector UInt64 R)
    (reads : ∀ i, registers[layout.input i] = encode (vector i))
    (modulus : registers[layout.modulus] = UInt64.ofNat Seed64.prime) :
    (Sequence.execute source (dot layout row output) registers)[output] =
      encode (∑ j, row j * vector j) := by
  let initialized := registers.set layout.accumulator 0
  have stored : initialized[layout.accumulator] = encode 0 := by simp [initialized, encode_zero]
  have initialReads : ∀ i, initialized[layout.input i] = encode (vector i) := by
    intro i
    simpa only [initialized, Fin.getElem_fin, Vector.getElem_set, Fin.val_inj,
      Ne.symm (layout.input_scratch i).1, ↓reduceIte] using reads i
  have initialModulus : initialized[layout.modulus] = UInt64.ofNat Seed64.prime := by
    simpa only [initialized, Fin.getElem_fin, Vector.getElem_set, Fin.val_inj, Ne.symm layout.modulus_accumulator,
      ↓reduceIte] using modulus
  have result := dotFold_accumulator layout row vector (List.finRange N) source initialized 0
    stored initialReads initialModulus
  simp only [Fin.getElem_fin] at result
  simp only [dot, Sequence.execute_append, Sequence.execute, Operation.eval,
    Fin.getElem_fin, Vector.getElem_set, ↓reduceIte, initialized, result, zero_add, ← Fin.sum_univ_def]

theorem dotStep_work {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field) (j : Fin N) :
    Sequence.work (dotStep (W := W) layout row j) = 5*R + 18 := by
  simp only [dotStep, Sequence.work, Operation.work]
  omega

theorem dotStep_queries {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field) (j : Fin N) :
    Sequence.queries (dotStep (W := W) layout row j) = 0 := rfl

theorem dotFold_work {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field)
    (indices : List (Fin N)) :
    Sequence.work (dotFold (W := W) layout row indices) = (5*R + 18)*indices.length := by
  induction indices with
  | nil => simp [dotFold, Sequence.work]
  | cons j tail ih =>
      simp only [dotFold, Sequence.work_append, dotStep_work, ih, List.length_cons]
      ring

theorem dotFold_queries {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field)
    (indices : List (Fin N)) : Sequence.queries (dotFold (W := W) layout row indices) = 0 := by
  induction indices with
  | nil => rfl
  | cons j tail ih => simp only [dotFold, Sequence.queries_append, dotStep_queries, ih, Nat.zero_add]

theorem dot_work {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field) (output : Fin R) :
    Sequence.work (dot (W := W) layout row output) = (5*R + 18)*N + 2*R + 5 := by
  simp only [dot, Sequence.work_append, dotFold_work, List.length_finRange, Sequence.work,
    Operation.work]
  omega

theorem dot_queries {W N R : Nat} (layout : DotLayout N R) (row : Fin N → Field) (output : Fin R) :
    Sequence.queries (dot (W := W) layout row output) = 0 := by
  simp only [dot, Sequence.queries_append, dotFold_queries, Sequence.queries, Nat.zero_add]

end Stochastic.Freivalds.Circuit
