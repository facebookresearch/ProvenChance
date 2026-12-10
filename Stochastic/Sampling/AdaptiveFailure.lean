-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.Rejection
public import Stochastic.Failure

@[expose] public section

namespace Stochastic.Rejection

open scoped ENNReal BigOperators

theorem option_map_none {α β : Type*} (p : Program (Option α)) (f : α → β) :
    (p.map (Option.map f)).law none = p.law none := by
  classical
  rw [Program.law_map, PMF.map_apply]
  have h (x : Option α) : (none : Option β) = x.map f ↔ x = none := by
    cases x <;> simp
  simp only [h]
  simp

/-- State-dependent rejection sampling from fresh finite uniform word draws.
The output type erases the sampled bound while retaining absorbing failure. -/
def adaptiveStep {α : Type*} (fuel words : Nat) (hw : 0 < words)
    (bound : Nat → α → Nat) (hb : ∀ k x, 0 < bound k x)
    (update : (k : Nat) → (x : α) → Fin (bound k x) → α) (k : Nat) (x : α) :
    Program (Option α) :=
  (bounded fuel words hw (bound k x) (hb k x)).map (Option.map (update k x))

theorem adaptiveStep_failure {α : Type*} (fuel words : Nat) (hw : 0 < words)
    (bound : Nat → α → Nat) (hb : ∀ k x, 0 < bound k x)
    (update : (k : Nat) → (x : α) → Fin (bound k x) → α) (k : Nat) (x : α) :
    (adaptiveStep fuel words hw bound hb update k x).law none =
      (((words % bound k x : Nat) : ENNReal) / words)^fuel := by
  rw [adaptiveStep, option_map_none, bounded_failure]

/-- A useful application of reachable-state failure composition. A model may
assign arbitrary behavior to unreachable states; only reachable rejection
rates enter the pre-execution budget. -/
theorem adaptiveLoop_failure {α : Type*} (fuel words : Nat) (hw : 0 < words)
    (bound : Nat → α → Nat) (hb : ∀ k x, 0 < bound k x)
    (update : (k : Nat) → (x : α) → Fin (bound k x) → α)
    (n : Nat) (initial : α) (δ : Nat → ENNReal)
    (h : ∀ k < n, ∀ x,
      (Program.optionLoop (adaptiveStep fuel words hw bound hb update) k initial).law (some x) ≠ 0 →
        (((words % bound k x : Nat) : ENNReal) / words)^fuel ≤ δ k) :
    (Program.optionLoop (adaptiveStep fuel words hw bound hb update) n initial).law none ≤
      ∑ k ∈ Finset.range n, δ k := by
  apply Program.optionLoop_failure_reachable
  intro k hk x hx
  rw [adaptiveStep_failure]
  exact h k hk x hx

end Stochastic.Rejection
