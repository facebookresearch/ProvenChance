-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Continuous.Budget
@[expose] public section

namespace Stochastic.ContinuousSampling.Algorithm
universe u
variable {α : Type u}

abbrev Chunks (count : Nat) := Fin count → EntropyVector.Words 4

/-- Fuel exhaustion is explicit for an unchecked algorithm. Pure returns do
not read or consume a chunk. A draw consumes one fresh 256-bit chunk. -/
def runChunks : (count : Nat) → Algorithm α → Chunks count → Option α
  | _, .pure value, _ => some value
  | 0, .sample _ _, _ => none
  | count+1, .sample distribution next, chunks =>
      runChunks count (next (distribution.native (chunks 0))) (fun index => chunks index.succ)
  | 0, .uniform _ _ _, _ => none
  | count+1, .uniform _ plan next, chunks =>
      runChunks count (next (plan.native (chunks 0))) (fun index => chunks index.succ)

@[simp] theorem runChunks_pure (count : Nat) (value : α) (chunks : Chunks count) :
    runChunks count (.pure value) chunks = some value := by
  cases count <;> rfl

theorem runChunks_isSome {program : Algorithm α} {count : Nat}
    (h : Budget program count) (chunks : Chunks count) : (runChunks count program chunks).isSome := by
  induction h with
  | pure value budget => simp only [runChunks_pure, Option.isSome_some]
  | sample distribution next budget continuations ih =>
      exact ih (distribution.native (chunks 0)) (fun index => chunks index.succ)
  | uniform count plan next budget continuations ih =>
      exact ih (plan.native (chunks 0)) (fun index => chunks index.succ)

/-- A checked replay has no arbitrary exhaustion fallback. Its proof of
sufficient fuel is erased from the executable. -/
def replay (program : Algorithm α) (count : Nat) (h : Budget program count)
    (chunks : Chunks count) : α := (runChunks count program chunks).get (runChunks_isSome h chunks)

theorem replay_pure (value : α) (count : Nat) (chunks : Chunks count) :
    replay (.pure value) count (Budget.pure value count) chunks = value := by
  simp only [replay, runChunks_pure, Option.get_some]

theorem replay_sample (distribution : Distribution) (next : Float → Algorithm α) (count : Nat)
    (h : ∀ value, Budget (next value) count) (chunks : Chunks (count+1)) :
    replay (.sample distribution next) (count+1) (Budget.sample distribution next count h) chunks =
      replay (next (distribution.native (chunks 0))) count (h (distribution.native (chunks 0)))
        (fun index => chunks index.succ) := rfl

theorem replay_uniform (size : Nat) (plan : UniformPlan size) (next : Fin size → Algorithm α)
    (count : Nat) (h : ∀ value, Budget (next value) count) (chunks : Chunks (count+1)) :
    replay (.uniform size plan next) (count+1) (Budget.uniform size plan next count h) chunks =
      replay (next (plan.native (chunks 0))) count (h (plan.native (chunks 0)))
        (fun index => chunks index.succ) := rfl

/-- The executable traversal is shared by IO and the pure reader interpreter.
Both distribution kinds consume exactly one four-word chunk at each draw. -/
def runWith {α : Type} {M : Type → Type} [Monad M] : Algorithm α → M (EntropyVector.Words 4) → M α
  | .pure value, _ => Pure.pure value
  | .sample distribution next, draw => do
      let words ← draw
      runWith (next (distribution.native words)) draw
  | .uniform _ plan next, draw => do
      let words ← draw
      runWith (next (plan.native words)) draw

/-- Execute this same syntax against the supplied byte reader. Each draw uses
the primitive's validated one-read 32-byte codec; IO failures propagate. -/
def runFromSource {α : Type} (program : Algorithm α) (readBytes : USize → IO ByteArray) : IO α :=
  runWith program (EntropyVector.fromSource readBytes 4)

end Stochastic.ContinuousSampling.Algorithm
