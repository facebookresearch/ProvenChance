-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.Presence
@[expose] public section
namespace Stochastic.AdaptiveCategorical.Tracked
variable {S : Type} {M : Nat}

noncomputable def trajectory (mass : S → Speculative.Mass M) (update : S → Fin M → S) (initialState : (Nat → Bool) → Option S) (initialSource : (Nat → Bool) → (Nat → Bool)) :
    Nat → (Nat → Bool) → Option S × (Nat → Bool) :=
  AdaptiveMarkovStream.trajectory initialState initialSource (output mass update) (suffix mass)

/-- Source positions are accumulated from the actual selected DDG semantic
executions, including adaptive changes of cached categorical table. -/
noncomputable def position (mass : S → Speculative.Mass M) (update : S → Fin M → S) (initialState : (Nat → Bool) → Option S) (initialSource : (Nat → Bool) → (Nat → Bool))
    (initialPosition : (Nat → Bool) → Nat) (bits : Nat → Bool) : Nat → Nat
  | 0 => initialPosition bits
  | n+1 => position mass update initialState initialSource initialPosition bits n+
    match (trajectory mass update initialState initialSource n bits).1 with
    | none => 0
    | some state => CategoricalDigits.executionCost ((CFTP.BitChoices.prepared (mass state)).streamExecution
        (trajectory mass update initialState initialSource n bits).2)

/-- The adaptive interpreter always retains the original bit stream at its
cumulative consumed position, even on null divergence events. -/
theorem source_at_position (mass : S → Speculative.Mass M) (update : S → Fin M → S)
    (initialState : (Nat → Bool) → Option S) (initialSource : (Nat → Bool) → (Nat → Bool))
    (initialPosition : (Nat → Bool) → Nat)
    (initialAt : ∀ bits, initialSource bits=FairBitStream.suffix (initialPosition bits) bits)
    (bits : Nat → Bool) (n : Nat) :
    (trajectory mass update initialState initialSource n bits).2=FairBitStream.suffix (position mass update initialState initialSource initialPosition bits n) bits := by
  induction n with
  | zero =>
    exact initialAt bits
  | succ n ih =>
    cases h : (trajectory mass update initialState initialSource n bits).1 with
    | none =>
      change suffix mass (trajectory mass update initialState initialSource n bits).1
        (trajectory mass update initialState initialSource n bits).2=_
      rw [h]
      change (trajectory mass update initialState initialSource n bits).2=_
      rw [position,h,Nat.add_zero]
      exact ih
    | some state =>
      change suffix mass (trajectory mass update initialState initialSource n bits).1
        (trajectory mass update initialState initialSource n bits).2=_
      rw [h]
      change (CFTP.BitChoices.prepared (mass state)).remainingStream (trajectory mass update initialState initialSource n bits).2=_
      rw [CategoricalDigits.Weights.remainingStream,position,h]
      rw [ih]
      funext i
      exact congrArg bits (Nat.add_assoc _ _ i).symm

/-- A successful adaptive next state has an actual accepted DDG execution;
the proof never assigns a category to divergence. -/
theorem successful_step (mass : S → Speculative.Mass M) (update : S → Fin M → S)
    (initialState : (Nat → Bool) → Option S) (initialSource : (Nat → Bool) → (Nat → Bool))
    (initialPosition : (Nat → Bool) → Nat)
    (initialAt : ∀ bits, initialSource bits=FairBitStream.suffix (initialPosition bits) bits)
    (bits : Nat → Bool) (n : Nat) (state next : S)
    (previous : (trajectory mass update initialState initialSource n bits).1=some state)
    (accepted : (trajectory mass update initialState initialSource (n+1) bits).1=some next) :
    nativeStep mass update (BitProgram.streamBit bits) state (position mass update initialState initialSource initialPosition bits n)=
      some (next,position mass update initialState initialSource initialPosition bits (n+1)) := by
  let data := CFTP.BitChoices.prepared (mass state)
  have outcome : (data.outcome (trajectory mass update initialState initialSource n bits).2).map (update state)=some next := by
    change output mass update (trajectory mass update initialState initialSource n bits).1
      (trajectory mass update initialState initialSource n bits).2=some next at accepted
    rw [previous] at accepted
    exact accepted
  cases execution : data.streamExecution (trajectory mass update initialState initialSource n bits).2 with
  | none =>
    rw [← data.streamExecution_outcome,execution,Option.map_none,Option.map_none] at outcome
    cases outcome
  | some result =>
    rcases result with ⟨⟨choice,cost⟩,terminal⟩
    have stateNext : update state choice=next := by
      rw [← data.streamExecution_outcome,execution,Option.map_some,Option.map_some] at outcome
      exact Option.some.inj outcome
    have acceptedAt := execution
    rw [source_at_position mass update initialState initialSource initialPosition initialAt bits n] at acceptedAt
    rw [← stateNext]
    have h := nativeStep_at_semantic mass update bits state (position mass update initialState initialSource initialPosition bits n)
      choice cost terminal acceptedAt
    have nextPosition : position mass update initialState initialSource initialPosition bits (n+1)=position mass update initialState initialSource initialPosition bits n+cost := by
      rw [position,previous]
      change position mass update initialState initialSource initialPosition bits n+CategoricalDigits.executionCost
        (data.streamExecution (trajectory mass update initialState initialSource n bits).2)=_
      rw [execution]
      rfl
    rw [nextPosition]
    exact h

end Stochastic.AdaptiveCategorical.Tracked
