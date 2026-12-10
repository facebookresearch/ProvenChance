-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Window.Execution
public import Stochastic.Randomness.FreshOracle.UniformLaw
@[expose] public section
namespace Stochastic.WatermarkWindow

/-- The global reference updates exactly the same complete context state;
its query address is the only choice made before observing the fresh word. -/
def update {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (state : State Context Token) (word : Word) : State Context Token :=
  ⟨kernel state.history word::state.history,(context state.history::state.recent).take window,
    insert (context state.history) state.seen,state.escaped⟩

/-- A finite query domain includes every admitted context and every time in
the checked generation horizon. The recursion makes exactly one query per step. -/
def globalProgram {C : Nat} {Token Word : Type} (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Word → Token) :
    (n time : Nat) → time+n≤H → State (Fin C) Token →
      OracleProgram (Fin C ⊕ Fin H) Word (State (Fin C) Token)
  | 0,_,_,state => .pure state
  | n+1,time,limit,state =>
    let point := context state.history
    let address : Fin C ⊕ Fin H := if point∈state.seen then .inr ⟨time,by omega⟩ else .inl point
    .query address (fun word => globalProgram H window context kernel n (time+1) (by omega)
      (update window context kernel state word))

/-- Restriction to finite time addresses changes no executed query. -/
theorem globalProgram_run {C : Nat} {Token Word : Type} (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Word → Token)
    (oracle : Fin C ⊕ Nat → Word) (n time : Nat) (limit : time+n≤H)
    (state : State (Fin C) Token) :
    (globalProgram H window context kernel n time limit state).run
      (fun address => match address with | .inl point => oracle (.inl point) | .inr t => oracle (.inr t.val))=
      globalRun window context kernel oracle n time state := by
  induction n generalizing time state with
  | zero => rfl
  | succ n ih =>
    simp only [globalProgram,OracleProgram.run,globalRun]
    rw [ih]
    congr 1
    by_cases repeated : context state.history∈state.seen
    · simp only [repeated,ite_true,update,globalStep]
    · simp only [repeated,ite_false,update,globalStep]

/-- Every earlier context address has already been recorded; every earlier
time address is strictly smaller than the current time. -/
def Earlier {C H : Nat} {Token : Type} (time : Nat) (state : State (Fin C) Token)
    (seen : Finset (Fin C ⊕ Fin H)) : Prop :=
  ∀ address∈seen, match address with | .inl point => point∈state.seen | .inr t => t.val<time

theorem globalProgram_fresh {C : Nat} {Token Word : Type} (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Word → Token)
    (n time : Nat) (limit : time+n≤H) (state : State (Fin C) Token)
    (seen : Finset (Fin C ⊕ Fin H)) (earlier : Earlier time state seen) :
    (globalProgram H window context kernel n time limit state).FreshOn seen := by
  induction n generalizing time state seen with
  | zero => trivial
  | succ n ih =>
    simp only [globalProgram,OracleProgram.FreshOn]
    constructor
    · by_cases repeated : context state.history∈state.seen
      · simp only [repeated,ite_true]
        intro member
        have impossible := earlier (.inr ⟨time,by omega⟩) member
        exact Nat.lt_irrefl time impossible
      · simp only [repeated,ite_false]
        intro member
        exact repeated (earlier (.inl (context state.history)) member)
    · intro word
      apply ih
      intro address member
      rcases Finset.mem_insert.mp member with rfl | previous
      · by_cases repeated : context state.history∈state.seen
        · simp only [repeated,ite_true];exact Nat.lt_succ_self time
        · simp only [repeated,ite_false,update];exact Finset.mem_insert_self _ _
      · have old := earlier address previous
        cases address with
        | inl point => exact Finset.mem_insert_of_mem old
        | inr t => exact old.trans (Nat.lt_succ_self time)

end Stochastic.WatermarkWindow
