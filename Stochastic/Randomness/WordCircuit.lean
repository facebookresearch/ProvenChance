-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Std
@[expose] public section

namespace Stochastic.WordCircuit

/-- Every instruction has fixed-width operands. There is no arbitrary
function, lookup table, or uncharged continuation in the instruction set. -/
inductive Operation (words registers : Nat) where
  | constant : UInt64 → Operation words registers
  | input : Fin words → Operation words registers
  | copy : Fin registers → Operation words registers
  | add : Fin registers → Fin registers → Operation words registers
  | sub : Fin registers → Fin registers → Operation words registers
  | mul : Fin registers → Fin registers → Operation words registers
  | div : Fin registers → Fin registers → Operation words registers
  | mod : Fin registers → Fin registers → Operation words registers
  | and : Fin registers → Fin registers → Operation words registers
  | or : Fin registers → Fin registers → Operation words registers
  | xor : Fin registers → Fin registers → Operation words registers
  | shiftLeft : Fin registers → Fin registers → Operation words registers
  | shiftRight : Fin registers → Fin registers → Operation words registers
  | equal : Fin registers → Fin registers → Operation words registers
  | less : Fin registers → Fin registers → Operation words registers
  | select : Fin registers → Fin registers → Fin registers → Operation words registers

def Operation.eval {W R : Nat} (input : Fin W → UInt64) (registers : Vector UInt64 R) :
    Operation W R → UInt64
  | .constant value => value
  | .input i => input i
  | .copy i => registers[i]
  | .add a b => registers[a] + registers[b]
  | .sub a b => registers[a] - registers[b]
  | .mul a b => registers[a] * registers[b]
  | .div a b => registers[a] / registers[b]
  | .mod a b => registers[a] % registers[b]
  | .and a b => registers[a] &&& registers[b]
  | .or a b => registers[a] ||| registers[b]
  | .xor a b => registers[a] ^^^ registers[b]
  | .shiftLeft a b => registers[a] <<< registers[b]
  | .shiftRight a b => registers[a] >>> registers[b]
  | .equal a b => if registers[a] = registers[b] then 1 else 0
  | .less a b => if registers[a] < registers[b] then 1 else 0
  | .select condition yes no => if registers[condition] = 0 then registers[no] else registers[yes]

/-- One unit per instruction and per operand read, with an extra unit for
the select. Word division is a fixed 64-bit machine operation. -/
def Operation.work {W R : Nat} : Operation W R → Nat
  | .constant _ => 1
  | .input _ => 2
  | .copy _ => 2
  | .select _ _ _ => 5
  | _ => 3

/-- A finite straight-line program. Conditional selection is an instruction,
so both possible computations count in the program description and budget. -/
inductive Code (words registers : Nat) where
  | halt : Fin registers → Code words registers
  | step : Fin registers → Operation words registers → Code words registers → Code words registers

def Code.execute {W R : Nat} (input : Fin W → UInt64) :
    Code W R → Vector UInt64 R → Bool
  | .halt output, registers => registers[output] != 0
  | .step destination operation next, registers =>
      next.execute input (registers.set destination (operation.eval input registers))

def Code.run {W R : Nat} (code : Code W R) (input : Fin W → UInt64) : Bool :=
  code.execute input (Vector.replicate R 0)

/-- Charge a full register-vector copy at each write. This bounds the
functional interpreter even when a native array cannot update in place. -/
def Code.work {W R : Nat} : Code W R → Nat
  | .halt _ => 2
  | .step _ operation next => operation.work + R + 1 + next.work

/-- Input delivery and register initialization are included. -/
def Code.cost {W R : Nat} (code : Code W R) : Nat := W + R + code.work

def Code.instructions {W R : Nat} : Code W R → Nat
  | .halt _ => 1
  | .step _ _ next => 1 + next.instructions

theorem Operation.work_positive {W R : Nat} (operation : Operation W R) :
    0 < operation.work := by cases operation <;> simp [Operation.work]

theorem Code.description_bounded {W R : Nat} (code : Code W R) :
    code.instructions ≤ code.cost := by
  suffices code.instructions ≤ code.work by
    exact Nat.le_trans this (by simp [Code.cost])
  induction code with
  | halt output => simp [instructions, work]
  | step destination operation next ih =>
      have positive := operation.work_positive
      simp only [instructions, work]
      omega

end Stochastic.WordCircuit
