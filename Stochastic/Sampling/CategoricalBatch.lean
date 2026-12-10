-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalFullSemantics

@[expose] public section
namespace Stochastic.CategoricalDigits

/-- All draw results are retained, including exhausted finite budgets. -/
structure Samples (M : Nat) where
  outputs : Array (Option (Fin M) × Nat) := #[]
  queries : Nat := 0
  accepted : Nat := 0
  exhausted : Nat := 0
  deriving DecidableEq

def Samples.push {M : Nat} (samples : Samples M) (result : Option (Fin M) × Nat) : Samples M :=
  { outputs := samples.outputs.push result
    queries := samples.queries+result.2
    accepted := samples.accepted+(if result.1.isSome then 1 else 0)
    exhausted := samples.exhausted+(if result.1.isSome then 0 else 1) }

/-- The same monadic draw is instantiated with the IO buffered reader and
with deterministic source models for execution checking. -/
def Weights.draw {M : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (data : Weights M) (fuel : Option Nat) (coin : m Bool) : m (Option (Fin M) × Nat) := do
  match fuel with
  | none =>
      let (category,queries) ← data.runUnbounded coin
      return (some category,queries)
  | some budget => BitProgram.interpret coin (data.cachedSampler budget)

/-- A tail-recursive batch threads the source state through every draw.
No draw is replaced or removed from the report. -/
def Weights.sampleLoop {M : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (data : Weights M) (fuel : Option Nat) (coin : m Bool) : Nat → Samples M → m (Samples M)
  | 0,samples => pure samples
  | count+1,samples => do
      let result ← data.draw fuel coin
      data.sampleLoop fuel coin count (samples.push result)

def Weights.sampleMany {M : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (data : Weights M) (count : Nat) (fuel : Option Nat) (coin : m Bool) : m (Samples M) :=
  data.sampleLoop fuel coin count {}

theorem Weights.draw_bounded {M : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (data : Weights M) (fuel : Nat) (coin : m Bool) :
    data.draw (some fuel) coin=BitProgram.interpret coin (data.cachedSampler fuel) := rfl

theorem Weights.draw_stream_bounded {M : Nat} (data : Weights M) (fuel : Nat)
    (bits : Nat → Bool) (position : Nat) :
    data.draw (some fuel) (BitProgram.streamBit bits) position =
      some (BitProgram.run (data.cachedSampler fuel) (fun i => bits (position+i.val)),
        position+(BitProgram.run (data.cachedSampler fuel) (fun i => bits (position+i.val))).2) := by
  rw [data.draw_bounded]
  exact BitProgram.interpret_stream _ bits position

theorem Weights.draw_stream_unbounded {M : Nat} (data : Weights M) (bits : Nat → Bool) :
    data.draw none (BitProgram.streamBit bits) 0 =
      (data.streamExecution bits).map (fun result => ((some result.1.1,result.1.2),result.2)) := by
  change ((data.runUnbounded (BitProgram.streamBit bits)) 0).bind
    (fun ((category,queries),position) => some ((some category,queries),position)) = _
  change (data.streamExecution bits).bind
    (fun ((category,queries),position) => some ((some category,queries),position)) = _
  cases data.streamExecution bits with
  | none => rfl
  | some result =>
      rcases result with ⟨⟨category,queries⟩,position⟩
      rfl

theorem Samples.push_size {M : Nat} (samples : Samples M) (result : Option (Fin M) × Nat) :
    (samples.push result).outputs.size=samples.outputs.size+1 := by
  simp only [Samples.push,Array.size_push]

theorem Samples.push_count {M : Nat} (samples : Samples M) (result : Option (Fin M) × Nat) :
    (samples.push result).accepted+(samples.push result).exhausted=
      samples.accepted+samples.exhausted+1 := by
  simp only [Samples.push]
  split_ifs <;> omega

end Stochastic.CategoricalDigits
