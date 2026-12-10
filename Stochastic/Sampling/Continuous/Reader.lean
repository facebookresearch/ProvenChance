-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.Continuous.Replay

@[expose] public section

namespace Stochastic.ContinuousSampling.Algorithm

/-- An IO-free byte reader used to state the source/replay refinement. Reader
exhaustion and codec errors are retained as `Except.error`; no value is supplied
after a failed read. -/
abbrev PureReader := StateT (List ByteArray) (Except String)

def readBytes (_request : USize) : PureReader ByteArray := fun bytes =>
  match bytes with
  | [] => .error "entropy byte reader exhausted"
  | bytes :: remaining => .ok (bytes,remaining)

def rejectBytes (reason : String) : PureReader (EntropyVector.Words 4) :=
  fun _ => .error reason

def decodedDraw : PureReader (EntropyVector.Words 4) :=
  EntropyVector.fromReader 4 readBytes rejectBytes

def runPure {α : Type} (program : Algorithm α) :
    List ByteArray → Except String (α × List ByteArray) :=
  (runWith program decodedDraw).run

theorem readBytes_cons (request : USize) (bytes : ByteArray) (remaining : List ByteArray) :
    (readBytes request).run (bytes :: remaining) = .ok (bytes,remaining) := rfl

theorem decodedDraw_cons (bytes : ByteArray) (remaining : List ByteArray) :
    decodedDraw.run (bytes :: remaining) =
      (EntropyVector.decode 4 bytes).map (fun words => (words,remaining)) := by
  unfold decodedDraw EntropyVector.fromReader
  rw [ite_eq_right (show ¬ 4 > EntropyVector.maxWords by decide)]
  rw [StateT.run_bind,readBytes_cons]
  rw [show (Except.ok (bytes,remaining) : Except String (ByteArray × List ByteArray)) =
    Pure.pure (bytes,remaining) from rfl,LawfulMonad.pure_bind]
  cases EntropyVector.decode 4 bytes <;> rfl

theorem decodedDraw_encode (words : EntropyVector.Words 4) (remaining : List ByteArray) :
    decodedDraw.run (EntropyVector.encode words :: remaining) = .ok (words,remaining) := by
  rw [decodedDraw_cons,EntropyVector.decode_encode]
  rfl

theorem runPure_pure {α : Type} (value : α) (bytes : List ByteArray) :
    runPure (.pure value) bytes = .ok (value,bytes) := rfl

theorem runPure_sample {α : Type} (distribution : Distribution) (next : Float → Algorithm α)
    (words : EntropyVector.Words 4) (remaining : List ByteArray) :
    runPure (.sample distribution next) (EntropyVector.encode words :: remaining) =
      runPure (next (distribution.native words)) remaining := by
  simp only [runPure,runWith,StateT.run_bind]
  rw [decodedDraw_encode]
  rfl

theorem runPure_uniform {α : Type} (size : Nat) (plan : UniformPlan size)
    (next : Fin size → Algorithm α) (words : EntropyVector.Words 4) (remaining : List ByteArray) :
    runPure (.uniform size plan next) (EntropyVector.encode words :: remaining) =
      runPure (next (plan.native words)) remaining := by
  simp only [runPure,runWith,StateT.run_bind]
  rw [decodedDraw_encode]
  rfl

/-- The shared executable traversal, including its actual byte codec, returns
exactly the certified replay value. Extra byte chunks may remain unread when
an adaptive branch returns early. This theorem makes no claim about an IO
device's physical probability law. -/
theorem runPure_replay {α : Type} {program : Algorithm α} {count : Nat}
    (h : Budget program count) (chunks : Chunks count) (remaining : List ByteArray) :
    (runPure program (List.ofFn (fun i => EntropyVector.encode (chunks i)) ++ remaining)).map Prod.fst =
      .ok (replay program count h chunks) := by
  induction h generalizing remaining with
  | pure value budget =>
      rw [runPure_pure,replay_pure]
      rfl
  | sample distribution next budget continuations ih =>
      rw [List.ofFn_succ,List.cons_append,runPure_sample,replay_sample]
      exact ih (distribution.native (chunks 0)) (fun i => chunks i.succ) remaining
  | uniform size plan next budget continuations ih =>
      rw [List.ofFn_succ,List.cons_append,runPure_uniform,replay_uniform]
      exact ih (plan.native (chunks 0)) (fun i => chunks i.succ) remaining

theorem runPure_sample_empty {α : Type} (distribution : Distribution) (next : Float → Algorithm α) :
    runPure (.sample distribution next) [] = .error "entropy byte reader exhausted" := rfl

theorem runPure_uniform_empty {α : Type} (size : Nat) (plan : UniformPlan size)
    (next : Fin size → Algorithm α) :
    runPure (.uniform size plan next) [] = .error "entropy byte reader exhausted" := rfl

end Stochastic.ContinuousSampling.Algorithm
