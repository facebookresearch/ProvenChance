-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.Budget

@[expose] public section

namespace Stochastic.Numeric.Budget

variable {α β : Type*}

/-- A general timed, guarded numerical loop. Failure is absorbing and skips
the remaining updates. The exact reference is absent from its executable state. -/
def runLoop (step : Nat → α → Option α) : Nat → Nat → Option α → Option α
  | 0, _k, state => state
  | n+1, k, state => state.bind (fun value =>
      (step k value).bind (fun next => runLoop step n (k+1) (some next)))

@[simp] theorem runLoop_none (step : Nat → α → Option α) (n k : Nat) :
    runLoop step n k none = none := by cases n <;> rfl

def referenceLoop (step : Nat → β → β) : Nat → Nat → β → β
  | 0, _k, value => value
  | n+1, k, value => referenceLoop step n (k+1) (step k value)

/-- Local correctness certificates compose through the actual native loop,
including time-dependent updates, branches, and explicit failures. -/
theorem runLoop_related (step : Nat → α → Option α) (exactStep : Nat → β → β)
    (relation : Nat → α → β → Prop)
    (hstep : ∀ k value exact next, relation k value exact → step k value = some next →
      relation (k+1) next (exactStep k exact))
    (n k : Nat) (value next : α) (exact : β) (hinit : relation k value exact)
    (h : runLoop step n k (some value) = some next) :
    relation (k+n) next (referenceLoop exactStep n k exact) := by
  induction n generalizing k value next exact with
  | zero => cases h; simpa only [Nat.add_zero, referenceLoop] using hinit
  | succ n ih =>
      change (step k value).bind (fun result => runLoop step n (k+1) (some result)) = some next at h
      obtain ⟨result, hs, hr⟩ := Option.bind_eq_some_iff.mp h
      have hlocal := hstep k value exact result hinit hs
      simpa only [show k+1+n = k+(n+1) by omega, referenceLoop] using
        ih (k+1) result next (exactStep k exact) hlocal hr

/-- Coefficients and additive errors are selected before execution. They can
represent Lipschitz amplification, contraction, and local rounding budgets. -/
def affineBudget (A b : Nat → ℚ) (initial : ℚ) : Nat → ℚ
  | 0 => initial
  | n+1 => A n*affineBudget A b initial n+b n

theorem affineBudget_nonneg (A b : Nat → ℚ) (hA : ∀ k, 0 ≤ A k) (hb : ∀ k, 0 ≤ b k)
    (initial : ℚ) (hi : 0 ≤ initial) (n : Nat) : 0 ≤ affineBudget A b initial n := by
  induction n with
  | zero => exact hi
  | succ n ih => exact add_nonneg (mul_nonneg (hA n) ih) (hb n)

theorem affineBudget_additive (initial b : ℚ) (n : Nat) :
    affineBudget (fun _ => 1) (fun _ => b) initial n = initial+(n : ℚ)*b := by
  induction n with
  | zero => simp only [affineBudget, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih => rw [affineBudget, ih]; push_cast; ring

/-- A pre-execution error budget for arbitrary metric-valued reference loops.
The local hypothesis must be proved for the actual guarded numerical update. -/
theorem runLoop_error {E : Type*} [PseudoMetricSpace E]
    (step : Nat → α → Option α) (exactStep : Nat → E → E) (decode : α → E)
    (A b : Nat → ℚ) (hA : ∀ k, 0 ≤ A k)
    (hstep : ∀ k value exact next, step k value = some next →
      dist (decode next) (exactStep k exact) ≤ (A k : ℝ)*dist (decode value) exact+(b k : ℝ))
    (initial : ℚ) (value next : α) (exact : E)
    (hinit : dist (decode value) exact ≤ (initial : ℝ)) (n : Nat)
    (h : runLoop step n 0 (some value) = some next) :
    dist (decode next) (referenceLoop exactStep n 0 exact) ≤ (affineBudget A b initial n : ℝ) := by
  have hp : ∀ k value exact next, dist (decode value) exact ≤ (affineBudget A b initial k : ℝ) →
      step k value = some next →
      dist (decode next) (exactStep k exact) ≤ (affineBudget A b initial (k+1) : ℝ) := by
    intro k value exact next hi hs
    have hm := mul_le_mul_of_nonneg_left hi (Rat.cast_nonneg.mpr (hA k))
    exact (hstep k value exact next hs).trans (by
      simpa only [affineBudget, Rat.cast_add, Rat.cast_mul] using add_le_add hm le_rfl)
  simpa only [Nat.zero_add] using runLoop_related step exactStep
    (fun k value exact => dist (decode value) exact ≤ (affineBudget A b initial k : ℝ))
    hp n 0 value next exact hinit h

end Stochastic.Numeric.Budget
