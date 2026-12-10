-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.CategoricalBlock.Law
public import Stochastic.Sampling.CategoricalBatchExecution

@[expose] public section

namespace Stochastic.CategoricalDigits

open MeasureTheory
open scoped ENNReal

/-- Explicit limits are checked before materializing a product alphabet.
The infinite-stream law/cost theorems apply to all finite block sizes; native
preparation rejects blocks outside this declared allocation profile. -/
structure BlockPlan (M n : Nat) where
  data : Weights M
  positive_count : 0 < n
  count_limit : n ≤ 4096
  alphabet_limit : M^n ≤ 32768

def Weights.prepareBlock {M : Nat} (data : Weights M) (n : Nat) : Option (BlockPlan M n) :=
  if hp : 0 < n then
    if hn : n ≤ 4096 then
      if _hM : M ≤ 32768 then
        if hA : M^n ≤ 32768 then some ⟨data,hp,hn,hA⟩ else none
      else none
    else none
  else none

theorem Weights.prepareBlock_complete {M n : Nat} (data : Weights M)
    (hp : 0 < n) (hn : n ≤ 4096) (hM : M ≤ 32768) (hA : M^n ≤ 32768) :
    data.prepareBlock n = some ⟨data,hp,hn,hA⟩ := by
  simp only [Weights.prepareBlock, dite_eq_left hp, dite_eq_left hn,
    dite_eq_left hM, dite_eq_left hA]

def BlockPlan.weights {M n : Nat} (plan : BlockPlan M n) : Weights (M^n) :=
  (plan.data.block n).materialized

theorem BlockPlan.weights_correct {M n : Nat} (plan : BlockPlan M n) :
    plan.weights = plan.data.block n :=
  (plan.data.block n).materialized_correct

def BlockPlan.program {M n : Nat} (plan : BlockPlan M n) (fuel : Nat) :
    BitProgram (Option (Vector (Fin M) n)) fuel :=
  (plan.weights.cachedSampler fuel).map
    (fun result => result.map (fun index => Vector.ofFn ((blockIndex M n).symm index)))

def BlockPlan.runBudget {M n : Nat} (plan : BlockPlan M n) {m : Type → Type} [Monad m]
    (coin : m Bool) (fuel : Nat) : m (Option (Vector (Fin M) n) × Nat) :=
  BitProgram.interpret coin (plan.program fuel)

/-- Unbounded execution uses the already proved least-fixed-point DDG driver.
Every accepted block reports its total actual bit count. -/
def BlockPlan.runUnbounded {M n : Nat} (plan : BlockPlan M n) {m : Type → Type}
    [Monad m] [Lean.Order.MonadTail m] (coin : m Bool) : m (Vector (Fin M) n × Nat) := do
  let (index,cost) ← plan.weights.runUnbounded coin
  return (Vector.ofFn ((blockIndex M n).symm index),cost)

def BlockPlan.executeFromSource {M n : Nat} (plan : BlockPlan M n)
    (readBytes : USize → IO ByteArray) (buffer : BitProgram.Buffer := {}) :
    IO ((Vector (Fin M) n × Nat) × BitProgram.Buffer) :=
  (plan.runUnbounded (BitProgram.systemBit readBytes)) buffer

def BlockPlan.execute {M n : Nat} (plan : BlockPlan M n) (buffer : BitProgram.Buffer := {}) :
    IO ((Vector (Fin M) n × Nat) × BitProgram.Buffer) := plan.executeFromSource IO.getRandomBytes buffer

theorem BlockPlan.program_correct {M n : Nat} (plan : BlockPlan M n) (fuel : Nat) :
    plan.program fuel = ((plan.data.block n).sampler fuel).map
      (fun result => result.map (fun index => Vector.ofFn ((blockIndex M n).symm index))) := by
  unfold BlockPlan.program
  rw [plan.weights_correct, Weights.cachedSampler_correct]

theorem BlockPlan.runBudget_stream {M n : Nat} (plan : BlockPlan M n)
    (fuel : Nat) (bits : Nat → Bool) :
    plan.runBudget (BitProgram.streamBit bits) fuel 0 =
      some (BitProgram.run (plan.program fuel) (fun i => bits i.val),
        (BitProgram.run (plan.program fuel) (fun i => bits i.val)).2) := by
  simpa only [Nat.zero_add, BlockPlan.runBudget] using
    BitProgram.interpret_stream (plan.program fuel) bits 0

def BlockPlan.streamExecution {M n : Nat} (plan : BlockPlan M n) (bits : Nat → Bool) :
    Option ((Vector (Fin M) n × Nat) × Nat) :=
  (plan.runUnbounded (BitProgram.streamBit bits)) 0

theorem BlockPlan.streamExecution_outcome {M n : Nat} (plan : BlockPlan M n) (bits : Nat → Bool) :
    (plan.streamExecution bits).map (fun result => fun i : Fin n => result.1.1[i.val]) =
      plan.data.blockOutcome n bits := by
  unfold BlockPlan.streamExecution BlockPlan.runUnbounded
  change ((plan.weights.streamExecution bits).bind (fun result =>
    some ((Vector.ofFn ((blockIndex M n).symm result.1.1),result.1.2),result.2))).map
      (fun result => fun i : Fin n => result.1.1[i.val]) = _
  rw [plan.weights_correct]
  unfold Weights.blockOutcome
  rw [← (plan.data.block n).streamExecution_outcome bits]
  cases h : (plan.data.block n).streamExecution bits with
  | none => rfl
  | some result =>
      simp only [Option.bind_some, Option.map_some, Vector.getElem_ofFn]

theorem BlockPlan.streamExecution_exact {M n : Nat} (plan : BlockPlan M n)
    (values : Fin n → Fin M) :
    FairBitStream.measure {bits | (plan.streamExecution bits).map
      (fun result => fun i : Fin n => result.1.1[i.val]) = some values} =
      ENNReal.ofReal (∏ i, plan.data.probability (values i)) := by
  simp_rw [plan.streamExecution_outcome]
  exact plan.data.block_outcome_exact n values

theorem BlockPlan.streamExecution_terminates {M n : Nat} (plan : BlockPlan M n) :
    FairBitStream.measure {bits | plan.streamExecution bits = none} = 0 := by
  have event : {bits | plan.streamExecution bits = none} =
      {bits | (plan.data.block n).outcome bits = none} := by
    ext bits
    have h := plan.streamExecution_outcome bits
    have left : (plan.streamExecution bits).map
        (fun result => fun i : Fin n => result.1.1[i.val]) = none ↔ plan.streamExecution bits = none :=
      Option.map_eq_none_iff
    have right : plan.data.blockOutcome n bits = none ↔ (plan.data.block n).outcome bits = none :=
      Option.map_eq_none_iff
    exact left.symm.trans ((congrArg (fun result => result = none) h).to_iff.trans right)
  rw [event]
  exact (plan.data.block n).almost_sure_termination

end Stochastic.CategoricalDigits
