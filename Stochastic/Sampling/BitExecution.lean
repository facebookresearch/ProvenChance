-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.BitProgram

@[expose] public section

/-! A shared interpreter and a buffered system-bit reader. The same bounded
program can be interpreted in `Program`, `IO`, or a caller's state monad.
The buffer retains unused bits between executions and requests a new word
only when the preceding word has been exhausted. Byte-reader failures are
propagated; a failed entropy read is never replaced by a deterministic bit.
-/

namespace Stochastic.BitProgram

variable {α : Type} {m : Type → Type} [Monad m]

def interpret (coin : m Bool) : {n : Nat} → BitProgram α n → m (α × Nat)
  | _,.pure value => Pure.pure (value,0)
  | _+1,.draw next => do
      let bit ← coin
      let output ← interpret coin (next bit)
      Pure.pure (increment output)

theorem interpret_program {n : Nat} (p : BitProgram α n) :
    interpret Program.coin p = evaluation p := by
  induction p with
  | pure => rfl
  | draw next ih =>
    simp only [interpret,evaluation,ih]
    rfl

structure Buffer where
  word : UInt64 := 0
  offset : Fin 65 := 64
  requests : Nat := 0
  deriving Repr, DecidableEq

def pop (buffer : Buffer) : Option (Bool × Buffer) :=
  if h : buffer.offset.val < 64 then
    some (buffer.word.toBitVec.getLsbD buffer.offset.val,
      {buffer with offset := ⟨buffer.offset.val+1,by omega⟩})
  else none

theorem pop_available (buffer : Buffer) (h : buffer.offset.val < 64) :
    pop buffer = some (buffer.word.toBitVec.getLsbD buffer.offset.val,
      {buffer with offset := ⟨buffer.offset.val+1,by omega⟩}) := by
  simp only [pop,dite_eq_left h]

theorem pop_empty (buffer : Buffer) (h : buffer.offset.val = 64) : pop buffer = none := by
  simp only [pop,h,Nat.lt_irrefl,dite_eq_right not_false]

def refill (word : UInt64) (buffer : Buffer) : Buffer :=
  ⟨word,0,buffer.requests+1⟩

def freshBit (word : UInt64) (buffer : Buffer) : Bool × Buffer :=
  (word.toBitVec.getLsbD 0,{refill word buffer with offset := 1})

def bufferedBit {m : Type → Type} [Monad m] (readWord : m UInt64) : StateT Buffer m Bool := fun buffer => do
  match pop buffer with
  | some result => return result
  | none =>
      let word ← readWord
      return freshBit word buffer

def systemBit (readBytes : USize → IO ByteArray) : StateT Buffer IO Bool :=
  bufferedBit (Entropy.fromSource readBytes)

def execute {n : Nat} (p : BitProgram α n) (buffer : Buffer := {}) : IO ((α × Nat) × Buffer) :=
  (interpret (systemBit IO.getRandomBytes) p) buffer

def executeFromSource {n : Nat} (p : BitProgram α n) (readBytes : USize → IO ByteArray)
    (buffer : Buffer := {}) : IO ((α × Nat) × Buffer) :=
  (interpret (systemBit readBytes) p) buffer

end Stochastic.BitProgram
