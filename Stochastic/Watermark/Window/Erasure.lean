-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Window.Execution
@[expose] public section
namespace Stochastic.WatermarkWindow

/-- The running generator stores only the bounded recent-context cache.
The all-history set is an analysis/audit value and is absent here. -/
structure LiveState (Context Token : Type) where
  history : List Token
  recent : List Context

def State.live {Context Token : Type} (state : State Context Token) : LiveState Context Token :=
  ⟨state.history,state.recent⟩

def liveStep {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (time : Nat) (state : LiveState Context Token) : LiveState Context Token :=
  let point := context state.history
  let word := oracle (if point∈state.recent then .inr time else .inl point)
  ⟨kernel state.history word::state.history,(point::state.recent).take window⟩

def liveRun {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) : Nat → Nat → LiveState Context Token → LiveState Context Token
  | 0,_,state => state
  | n+1,time,state => liveRun window context kernel oracle n (time+1) (liveStep window context kernel oracle time state)

/-- Erasing audit history preserves the actual one-step generator exactly. -/
theorem step_live {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (time : Nat) (state : State Context Token) :
    (step window context kernel oracle time state).live=liveStep window context kernel oracle time state.live := rfl

/-- The production cache interpreter is the projection of the audited
trajectory used to bound evicted-context repeats. -/
theorem run_live {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (n time : Nat) (state : State Context Token) :
    (run window context kernel oracle n time state).live=liveRun window context kernel oracle n time state.live := by
  induction n generalizing time state with
  | zero => rfl
  | succ n ih =>
    rw [run,liveRun,ih,step_live]

/-- The context cache never exceeds the supplied window. -/
theorem liveRun_cache_bound {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (n time : Nat) (state : LiveState Context Token)
    (initialBound : state.recent.length≤window) :
    (liveRun window context kernel oracle n time state).recent.length≤window := by
  induction n generalizing time state with
  | zero => exact initialBound
  | succ n ih =>
    apply ih (time+1) (liveStep window context kernel oracle time state)
    exact List.length_take_le _ _

end Stochastic.WatermarkWindow
