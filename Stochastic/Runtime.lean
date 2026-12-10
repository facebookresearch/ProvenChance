-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Program

@[expose] public section

/-!
# Seeded execution of finite randomized programs

SplitMix64 supplies reproducible pseudo-random words. Rejection sampling avoids
modulo bias under an ideal uniform-word specification. `Randomness.SplitMix`
proves uniform word marginals under a uniform initial seed. Joint independence
requires a separate source specification.
-/

namespace Stochastic

/-- Explicit generator state; executions do not use a global seed. -/
structure Generator where
  state : UInt64
  deriving Repr, BEq, DecidableEq

/-- Execution reports unsupported ranges and exhausted rejection budgets. -/
inductive SamplingError where
  | unsupportedBound (bound : Nat)
  | exhausted (bound : Nat)
  deriving Repr, BEq, DecidableEq

namespace Generator

/-- The published SplitMix64 output permutation. -/
def mix (state : UInt64) : UInt64 :=
  let z₁ := (state ^^^ (state >>> 30)) * 0xbf58476d1ce4e5b9
  let z₂ := (z₁ ^^^ (z₁ >>> 27)) * 0x94d049bb133111eb
  z₂ ^^^ (z₂ >>> 31)

/-- A SplitMix64 step, using wrapping 64-bit arithmetic. -/
def next (g : Generator) : UInt64 × Generator :=
  let state := g.state + 0x9e3779b97f4a7c15
  (mix state, ⟨state⟩)

/-- A rejection loop parametrized by its state transition. Keeping the word
source explicit permits proofs and alternative certified generators to share
the runtime protocol. `sampleFin` computes the acceptance limit. -/
def rejectWith {State Word : Type*} (nextWord : State → Word × State)
    (wordNat : Word → Nat) (attempts bound : Nat) (positive : 0 < bound)
    (limit : Nat) (g : State) : Except SamplingError (Fin bound × State) :=
  match attempts with
  | 0 => .error (.exhausted bound)
  | attempts + 1 =>
      let (word, g') := nextWord g
      if wordNat word < limit then
        .ok (⟨wordNat word % bound, Nat.mod_lt _ positive⟩, g')
      else
        rejectWith nextWord wordNat attempts bound positive limit g'

def reject (attempts bound : Nat) (positive : 0 < bound)
    (limit : Nat) (g : Generator) : Except SamplingError (Fin bound × Generator) :=
  rejectWith next UInt64.toNat attempts bound positive limit g

/-- Draw from `[0, bound)` by accepting a prefix containing an equal number of
representatives of every residue. A singleton draw consumes no generator word.
The full range `2^64` is supported; larger ranges return an explicit error. -/
def sampleFin (bound : Nat) (positive : 0 < bound) (g : Generator)
    (attempts : Nat := 128) : Except SamplingError (Fin bound × Generator) :=
  if bound = 1 then
    .ok (⟨0, positive⟩, g)
  else if bound ≤ UInt64.size then
    reject attempts bound positive ((UInt64.size / bound) * bound) g
  else
    .error (.unsupportedBound bound)

end Generator

namespace Program

universe u v

variable {α : Type u} {β : Type v}

/-- Run a program, threading the generator through every draw and continuation.
The returned state can continue another execution without reseeding. -/
def run (p : Program α) (g : Generator) (attempts : Nat := 128) :
    Except SamplingError (α × Generator) :=
  match p with
  | .pure a => .ok (a, g)
  | .draw n hn next =>
      match g.sampleFin n hn attempts with
      | .error e => .error e
      | .ok (i, g') => run (next i) g' attempts

/-- Execution preserves sequencing and threads exactly the resulting state. -/
theorem run_bind (p : Program α) (f : α → Program β) (g : Generator) (attempts : Nat) :
    (p.bind f).run g attempts =
      match p.run g attempts with
      | .error e => .error e
      | .ok (a, g') => (f a).run g' attempts := by
  induction p generalizing g with
  | pure a => rfl
  | draw n hn next ih =>
      simp only [draw_bind, run]
      cases h : g.sampleFin n hn attempts with
      | error e => rfl
      | ok result =>
          rcases result with ⟨i, g'⟩
          exact ih i g'

/-- Execution commutes with deterministic post-processing. -/
theorem run_map (p : Program α) (f : α → β) (g : Generator) (attempts : Nat) :
    (p.map f).run g attempts =
      match p.run g attempts with
      | .error e => .error e
      | .ok (a, g') => .ok (f a, g') := by
  rw [map, run_bind]
  rfl

end Program

end Stochastic
