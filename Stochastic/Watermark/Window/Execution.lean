-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.AdaptiveOracle
public import Stochastic.Randomness.Approximation
@[expose] public section
namespace Stochastic.WatermarkWindow

/-- A bounded recent-context cache and a proof/audit set of all previous
contexts. The generator records every evicted-context repeat. -/
structure State (Context Token : Type) where
  history : List Token
  recent : List Context
  seen : Finset Context
  escaped : Bool

def initial {Context Token : Type} : State Context Token := ⟨[],[],∅,false⟩

/-- Windowed deduplication uses a fresh time entry for a recent repeat and
the context's retained key entry otherwise. -/
def step {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (time : Nat) (state : State Context Token) : State Context Token :=
  let point := context state.history
  let inside := point∈state.recent
  let escaped := decide (point∈state.seen ∧ point∉state.recent)
  let word := oracle (if inside then .inr time else .inl point)
  ⟨kernel state.history word::state.history,(point::state.recent).take window,
    insert point state.seen,state.escaped||escaped⟩

/-- Global deduplication is the coupled reference: a context key is read only
on first occurrence, and a fresh time entry is used thereafter. -/
def globalStep {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (time : Nat) (state : State Context Token) : State Context Token :=
  let point := context state.history
  let word := oracle (if point∈state.seen then .inr time else .inl point)
  ⟨kernel state.history word::state.history,(point::state.recent).take window,
    insert point state.seen,state.escaped⟩

def run {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) : Nat → Nat → State Context Token → State Context Token
  | 0,_,state => state
  | n+1,time,state => run window context kernel oracle n (time+1) (step window context kernel oracle time state)

def globalRun {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) : Nat → Nat → State Context Token → State Context Token
  | 0,_,state => state
  | n+1,time,state => globalRun window context kernel oracle n (time+1) (globalStep window context kernel oracle time state)

/-- Recent entries are always previous complete contexts, not hash digests. -/
def Valid {Context Token : Type} (state : State Context Token) : Prop :=
  ∀ point∈state.recent, point∈state.seen

theorem initial_valid {Context Token : Type} : Valid (initial : State Context Token) := by
  intro point absent
  cases absent

theorem step_valid {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (time : Nat) (state : State Context Token) (valid : Valid state) :
    Valid (step window context kernel oracle time state) := by
  intro point member
  have full := List.mem_of_mem_take member
  simp only [List.mem_cons] at full
  rcases full with rfl | previous
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (valid point previous)

theorem escaped_persists {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (n time : Nat) (state : State Context Token)
    (escaped : state.escaped=true) : (run window context kernel oracle n time state).escaped=true := by
  induction n generalizing time state with
  | zero => exact escaped
  | succ n ih =>
    apply ih (time+1) (step window context kernel oracle time state)
    simp only [step,escaped,Bool.true_or]

/-- When no evicted-context repeat occurs at this step, both generators use
exactly the same oracle entry and token kernel. -/
theorem step_eq_global {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (time : Nat) (state : State Context Token) (valid : Valid state)
    (noEscape : (step window context kernel oracle time state).escaped=false) :
    step window context kernel oracle time state=globalStep window context kernel oracle time state := by
  change (state.escaped || decide (context state.history∈state.seen ∧ context state.history∉state.recent))=false at noEscape
  have flags := Bool.or_eq_false_iff.mp noEscape
  have noForgotten : ¬(context state.history∈state.seen ∧ context state.history∉state.recent) :=
    decide_eq_false_iff_not.mp flags.2
  have same : context state.history∈state.recent ↔ context state.history∈state.seen := by
    constructor
    · exact valid _
    · intro previous
      by_contra absent
      exact noForgotten ⟨previous,absent⟩
  simp [step,globalStep,same,flags.1]

end Stochastic.WatermarkWindow
