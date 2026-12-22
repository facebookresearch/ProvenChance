-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.WordCircuit
@[expose] public section

namespace Stochastic.WordCircuit

def Operation.reindex {W V R : Nat} (f : Fin W → Fin V) : Operation W R → Operation V R
  | .constant x => .constant x
  | .input i => .input (f i)
  | .copy i => .copy i
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .div a b => .div a b
  | .mod a b => .mod a b
  | .and a b => .and a b
  | .or a b => .or a b
  | .xor a b => .xor a b
  | .shiftLeft a b => .shiftLeft a b
  | .shiftRight a b => .shiftRight a b
  | .equal a b => .equal a b
  | .less a b => .less a b
  | .select a b c => .select a b c

theorem Operation.eval_reindex {W V R : Nat} (f : Fin W → Fin V)
    (source : Fin V → UInt64) (registers : Vector UInt64 R) (operation : Operation W R) :
    (operation.reindex f).eval source registers = operation.eval (source ∘ f) registers := by
  cases operation <;> rfl

theorem Operation.work_reindex {W V R : Nat} (f : Fin W → Fin V) (operation : Operation W R) :
    (operation.reindex f).work = operation.work := by
  cases operation <;> rfl

def Code.reindex {W V R : Nat} (f : Fin W → Fin V) : Code W R → Code V R
  | .halt output => .halt output
  | .step destination operation next => .step destination (operation.reindex f) (next.reindex f)

theorem Code.execute_reindex {W V R : Nat} (f : Fin W → Fin V)
    (source : Fin V → UInt64) (code : Code W R) (registers : Vector UInt64 R) :
    (code.reindex f).execute source registers = code.execute (source ∘ f) registers := by
  induction code generalizing registers with
  | halt output => rfl
  | step destination operation next ih =>
      simp only [reindex, execute, Operation.eval_reindex, ih]

theorem Code.work_reindex {W V R : Nat} (f : Fin W → Fin V) (code : Code W R) :
    (code.reindex f).work = code.work := by
  induction code with
  | halt output => rfl
  | step destination operation next ih => simp only [reindex, work, Operation.work_reindex, ih]

end Stochastic.WordCircuit
