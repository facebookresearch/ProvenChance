-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.WordCircuit
@[expose] public section

namespace Stochastic.WordCircuit

abbrev Instruction (W R : Nat) := Fin R × Operation W R
abbrev Sequence (W R : Nat) := List (Instruction W R)

def Sequence.execute {W R : Nat} (source : Fin W → UInt64) :
    Sequence W R → Vector UInt64 R → Vector UInt64 R
  | [], registers => registers
  | (destination, operation) :: next, registers =>
      Sequence.execute source next (registers.set destination (operation.eval source registers))

def Sequence.compile {W R : Nat} : Sequence W R → Code W R → Code W R
  | [], next => next
  | (destination, operation) :: tail, next => .step destination operation (Sequence.compile tail next)

theorem Sequence.compile_execute {W R : Nat} (sequence : Sequence W R)
    (next : Code W R) (source : Fin W → UInt64) (registers : Vector UInt64 R) :
    (sequence.compile next).execute source registers =
      next.execute source (sequence.execute source registers) := by
  induction sequence generalizing registers with
  | nil => rfl
  | cons instruction tail ih =>
      rcases instruction with ⟨destination, operation⟩
      exact ih _

theorem Sequence.execute_append {W R : Nat} (first second : Sequence W R)
    (source : Fin W → UInt64) (registers : Vector UInt64 R) :
    (first ++ second).execute source registers =
      second.execute source (first.execute source registers) := by
  induction first generalizing registers with
  | nil => rfl
  | cons instruction tail ih =>
      rcases instruction with ⟨destination, operation⟩
      exact ih _

def Sequence.work {W R : Nat} : Sequence W R → Nat
  | [] => 0
  | (_, operation) :: next => operation.work + R + 1 + Sequence.work next

def Sequence.queries {W R : Nat} : Sequence W R → Nat
  | [] => 0
  | (_, operation) :: next => (match operation with | .input _ => 1 | _ => 0) + Sequence.queries next

theorem Sequence.compile_work {W R : Nat} (sequence : Sequence W R) (next : Code W R) :
    (sequence.compile next).work = sequence.work + next.work := by
  induction sequence with
  | nil => simp [compile, work]
  | cons instruction tail ih =>
      rcases instruction with ⟨destination, operation⟩
      simp only [compile, Code.work, work, ih]
      omega

theorem Sequence.work_append {W R : Nat} (first second : Sequence W R) :
    (first ++ second).work = first.work + second.work := by
  induction first with
  | nil => simp [work]
  | cons instruction tail ih =>
      rcases instruction with ⟨destination, operation⟩
      simp only [List.cons_append, work, ih]
      omega

theorem Sequence.queries_append {W R : Nat} (first second : Sequence W R) :
    (first ++ second).queries = first.queries + second.queries := by
  induction first with
  | nil => simp [queries]
  | cons instruction tail ih =>
      rcases instruction with ⟨destination, operation⟩
      simp only [List.cons_append, queries, ih]
      omega

end Stochastic.WordCircuit
