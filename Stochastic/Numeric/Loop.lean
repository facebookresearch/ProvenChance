-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.Budget

@[expose] public section

namespace Stochastic.Numeric.Budget

def zero : Value := ⟨0.0, 0, by decide, 0, le_rfl⟩

def foldAdd (plan : Plan) : Value → List Value → Option Value
  | initial, [] => some initial
  | initial, value :: rest =>
    (add plan initial value).bind (fun next => foldAdd plan next rest)

/-- The error invariant follows the actual chronological Float additions,
even when a check fails in the middle of the loop. -/
theorem foldAdd_related (plan : Plan) (values : List Value) (xs : List ℝ)
    (hinputs : List.Forall₂ Value.Related values xs) (initial result : Value) (x : ℝ)
    (hx : initial.Related x) (h : foldAdd plan initial values = some result) :
    result.Related (xs.foldl (·+·) x) := by
  induction hinputs generalizing initial result x with
  | nil => cases h; exact hx
  | @cons value y values ys hvalue hrest ih =>
    obtain ⟨next, hn, ht⟩ := Option.bind_eq_some_iff.mp h
    exact ih next result (x+y) (add_related plan initial value next x y hx hvalue hn) ht

theorem foldAdd_radius (plan : Plan) (values : List Value) (initial result : Value)
    (h : foldAdd plan initial values = some result) :
    result.radius = initial.radius+(values.map Value.radius).sum+(values.length : ℚ)*plan.allowance := by
  induction values generalizing initial result with
  | nil => cases h; simp
  | cons value rest ih =>
    obtain ⟨next, hn, ht⟩ := Option.bind_eq_some_iff.mp h
    have hr := (finish_sound plan _ _ _ _ next hn).2.1
    rw [ih next result ht, hr]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- A bound determined by the input budget, sample count, and per-operation
plan. No exact execution trajectory is computed to obtain this bound. -/
theorem foldAdd_apriori (plan : Plan) (values : List Value) (r : ℚ)
    (hvalues : ∀ value ∈ values, value.radius ≤ r) (initial result : Value)
    (h : foldAdd plan initial values = some result) :
    result.radius ≤ initial.radius+(values.length : ℚ)*(r+plan.allowance) := by
  have hs : (values.map Value.radius).sum ≤ (values.length : ℚ)*r := by
    clear h
    induction values with
    | nil => simp
    | cons value rest ih =>
      have hv := hvalues value (List.mem_cons_self)
      have hr := ih (fun v hv => hvalues v (List.mem_cons_of_mem value hv))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  rw [foldAdd_radius plan values initial result h]
  linarith

def checkRange (cap : ℚ) (value : Value) : Option Value :=
  if |value.represented| < cap then some value else none

/-- Crossing a declared finite range can be bounded through the exact
observable and its a priori error budget. This is useful for stochastic
overflow guards; arithmetic-check failures remain a separate event. -/
theorem range_failure (cap : ℚ) (value : Value) (x R : ℝ) (h : value.Related x)
    (hr : (value.radius : ℝ) ≤ R) (hf : checkRange cap value = none) :
    (cap : ℝ)-R ≤ |x| := by
  have hc : cap ≤ |value.represented| := by
    unfold checkRange at hf
    split at hf
    · contradiction
    · exact le_of_not_gt ‹_›
  have hcR : (cap : ℝ) ≤ |(value.represented : ℝ)| := by exact_mod_cast hc
  unfold Value.Related at h
  have ht := abs_sub_abs_le_abs_sub (value.represented : ℝ) x
  linarith

end Stochastic.Numeric.Budget
