-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Window.Execution
@[expose] public section
namespace Stochastic.WatermarkWindow

/-- A complete recent cache has every past context. This condition is derived
when the window covers the finite generation horizon. -/
def Complete {Context Token : Type} (state : State Context Token) : Prop :=
  ∀ point, point∈state.seen ↔ point∈state.recent

theorem initial_complete {Context Token : Type} : Complete (initial : State Context Token) := by
  intro point
  simp only [initial,Finset.notMem_empty,List.not_mem_nil]

theorem step_complete {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (time : Nat) (state : State Context Token)
    (complete : Complete state) (room : state.recent.length+1≤window) :
    Complete (step window context kernel oracle time state) := by
  intro point
  simp only [step,Finset.mem_insert]
  rw [List.take_of_length_le (by simpa only [List.length_cons] using room)]
  simp only [List.mem_cons,complete point]

theorem step_no_escape {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (time : Nat) (state : State Context Token)
    (complete : Complete state) (unescaped : state.escaped=false) :
    (step window context kernel oracle time state).escaped=false := by
  simp only [step,unescaped,Bool.false_or,decide_eq_false_iff_not]
  intro forgotten
  exact forgotten.2 ((complete _).mp forgotten.1)

/-- A window covering all remaining calls prevents forgotten repeats on
every adaptive trajectory and every key, rather than merely in expectation. -/
theorem full_cache_unescaped {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (n time : Nat) (state : State Context Token)
    (complete : Complete state) (unescaped : state.escaped=false) (room : state.recent.length+n≤window) :
    (run window context kernel oracle n time state).escaped=false := by
  induction n generalizing time state with
  | zero => exact unescaped
  | succ n ih =>
    apply ih (time+1) (step window context kernel oracle time state)
      (step_complete window context kernel oracle time state complete (by omega))
      (step_no_escape window context kernel oracle time state complete unescaped)
    simp only [step]
    rw [List.take_of_length_le (by simpa only [List.length_cons] using (show state.recent.length+1≤window by omega)),List.length_cons]
    omega

end Stochastic.WatermarkWindow
