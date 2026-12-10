-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Window.Execution
@[expose] public section
namespace Stochastic.WatermarkWindow

/-- A final unescaped trace implies its initial escape flag was false. -/
theorem initial_unescaped {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (n time : Nat) (state : State Context Token)
    (unescaped : (run window context kernel oracle n time state).escaped=false) : state.escaped=false := by
  cases flag : state.escaped with
  | false => rfl
  | true =>
    have h := escaped_persists window context kernel oracle n time state flag
    rw [unescaped] at h
    cases h

/-- The two complete, adaptive token traces are identical whenever no
context recurs after eviction from the bounded deduplication window. -/
theorem run_eq_global_of_unescaped {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (oracle : Context ⊕ Nat → Word) (n time : Nat) (state : State Context Token)
    (valid : Valid state) (unescaped : (run window context kernel oracle n time state).escaped=false) :
    run window context kernel oracle n time state=globalRun window context kernel oracle n time state := by
  induction n generalizing time state with
  | zero => rfl
  | succ n ih =>
    have nextUnescaped := initial_unescaped window context kernel oracle n (time+1)
      (step window context kernel oracle time state) unescaped
    have stepEq := step_eq_global window context kernel oracle time state valid nextUnescaped
    rw [run,globalRun]
    rw [ih (time+1) (step window context kernel oracle time state)
      (step_valid window context kernel oracle time state valid) unescaped,stepEq]

end Stochastic.WatermarkWindow
