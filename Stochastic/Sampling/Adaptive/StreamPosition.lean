-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.NativePrefix
@[expose] public section
namespace Stochastic.AdaptiveCategorical
variable {S : Type} {M : Nat}

noncomputable def streamTrajectory (mass : S → Speculative.Mass M) (update : S → Fin M → S) (initial : S) :
    Nat → (Nat → Bool) → Option S × (Nat → Bool) :=
  AdaptiveMarkovStream.trajectory (fun _ => some initial) id (output mass update) (suffix mass)

/-- Source positions are accumulated from the actual selected DDG semantic
executions, including adaptive changes of cached categorical table. -/
noncomputable def streamPosition (mass : S → Speculative.Mass M) (update : S → Fin M → S) (initial : S)
    (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => streamPosition mass update initial bits n+
    match (streamTrajectory mass update initial n bits).1 with
    | none => 0
    | some state => CategoricalDigits.executionCost ((CFTP.BitChoices.prepared (mass state)).streamExecution
        (streamTrajectory mass update initial n bits).2)

/-- The adaptive interpreter always retains the original bit stream at its
cumulative consumed position, even on null divergence events. -/
theorem source_at_position (mass : S → Speculative.Mass M) (update : S → Fin M → S)
    (initial : S) (bits : Nat → Bool) (n : Nat) :
    (streamTrajectory mass update initial n bits).2=FairBitStream.suffix (streamPosition mass update initial bits n) bits := by
  induction n with
  | zero =>
    funext i
    simp only [streamTrajectory,AdaptiveMarkovStream.trajectory,id,streamPosition,FairBitStream.suffix,Nat.zero_add]
  | succ n ih =>
    cases h : (streamTrajectory mass update initial n bits).1 with
    | none =>
      change suffix mass (streamTrajectory mass update initial n bits).1
        (streamTrajectory mass update initial n bits).2=_
      rw [h]
      change (streamTrajectory mass update initial n bits).2=_
      rw [streamPosition,h,Nat.add_zero]
      exact ih
    | some state =>
      change suffix mass (streamTrajectory mass update initial n bits).1
        (streamTrajectory mass update initial n bits).2=_
      rw [h]
      change (CFTP.BitChoices.prepared (mass state)).remainingStream (streamTrajectory mass update initial n bits).2=_
      rw [CategoricalDigits.Weights.remainingStream,streamPosition,h]
      rw [ih]
      funext i
      exact congrArg bits (Nat.add_assoc _ _ i).symm

/-- A successful adaptive next state has an actual accepted DDG execution;
the proof never assigns a category to divergence. -/
theorem successful_step (mass : S → Speculative.Mass M) (update : S → Fin M → S)
    (initial : S) (bits : Nat → Bool) (n : Nat) (state next : S)
    (previous : (streamTrajectory mass update initial n bits).1=some state)
    (accepted : (streamTrajectory mass update initial (n+1) bits).1=some next) :
    nativeStep mass update (BitProgram.streamBit bits) state (streamPosition mass update initial bits n)=
      some (next,streamPosition mass update initial bits (n+1)) := by
  let data := CFTP.BitChoices.prepared (mass state)
  have outcome : (data.outcome (streamTrajectory mass update initial n bits).2).map (update state)=some next := by
    change output mass update (streamTrajectory mass update initial n bits).1
      (streamTrajectory mass update initial n bits).2=some next at accepted
    rw [previous] at accepted
    exact accepted
  cases execution : data.streamExecution (streamTrajectory mass update initial n bits).2 with
  | none =>
    rw [← data.streamExecution_outcome,execution,Option.map_none,Option.map_none] at outcome
    cases outcome
  | some result =>
    rcases result with ⟨⟨choice,cost⟩,position⟩
    have stateNext : update state choice=next := by
      rw [← data.streamExecution_outcome,execution,Option.map_some,Option.map_some] at outcome
      exact Option.some.inj outcome
    have acceptedAt := execution
    rw [source_at_position] at acceptedAt
    rw [← stateNext]
    have h := nativeStep_at_semantic mass update bits state (streamPosition mass update initial bits n)
      choice cost position acceptedAt
    have nextPosition : streamPosition mass update initial bits (n+1)=streamPosition mass update initial bits n+cost := by
      rw [streamPosition,previous]
      change streamPosition mass update initial bits n+CategoricalDigits.executionCost
        (data.streamExecution (streamTrajectory mass update initial n bits).2)=_
      rw [execution]
      rfl
    rw [nextPosition]
    exact h

end Stochastic.AdaptiveCategorical
