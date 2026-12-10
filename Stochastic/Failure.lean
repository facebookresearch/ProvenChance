-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Law
public import Stochastic.Optional
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Stochastic.Program

open scoped ENNReal
open scoped BigOperators

variable {α β : Type*}

/-- Failure is absorbing: no subsequent sampling or arithmetic is executed. -/
def optionBind (p : Program (Option α)) (next : α → Program (Option β)) : Program (Option β) :=
  p.bind (fun value => match value with
    | none => .pure none
    | some x => next x)

/-- Conditional failure budgets compose under the actual finite program law.
The continuation may depend on the state and use additional randomness. -/
theorem optionBind_failure (p : Program (Option α)) (next : α → Program (Option β))
    (δ : ENNReal) (h : ∀ x, (next x).law none ≤ δ) :
    (p.optionBind next).law none ≤ p.law none+δ := by
  classical
  rw [optionBind, law_bind, PMF.bind_apply]
  calc
    _ ≤ ∑' value : Option α, (p.law value*δ + if value = none then p.law none else 0) := by
      apply tsum_le_tsum
      intro value
      cases value with
      | none =>
        simp only [law_pure, PMF.pure_apply, ite_true, mul_one]
        exact le_add_of_nonneg_left (show (0 : ENNReal) ≤ p.law none*δ from zero_le)
      | some x =>
        simp only [Option.some_ne_none, ite_false, add_zero]
        exact mul_le_mul_of_nonneg_left (h x) (show (0 : ENNReal) ≤ p.law (some x) from zero_le)
    _ = δ+p.law none := by
      rw [tsum_add, ENNReal.tsum_mul_right, p.law.tsum_coe, one_mul]
      simp
    _ = _ := add_comm _ _

/-- Only states with nonzero probability need a continuation budget. This is
useful for arithmetic safety invariants: unreachable overflow states need not
be assigned the vacuous allowance one. -/
theorem optionBind_failure_reachable (p : Program (Option α)) (next : α → Program (Option β))
    (δ : ENNReal) (h : ∀ x, p.law (some x) ≠ 0 → (next x).law none ≤ δ) :
    (p.optionBind next).law none ≤ p.law none + δ := by
  classical
  rw [optionBind, law_bind, PMF.bind_apply]
  calc
    _ ≤ ∑' value : Option α, (p.law value * δ + if value = none then p.law none else 0) := by
      apply tsum_le_tsum
      intro value
      cases value with
      | none =>
        simp only [law_pure, PMF.pure_apply, ite_true, mul_one]
        exact le_add_of_nonneg_left (show (0 : ENNReal) ≤ p.law none * δ from zero_le)
      | some x =>
        simp only [Option.some_ne_none, ite_false, add_zero]
        by_cases hx : p.law (some x) = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_left (h x hx) (show (0 : ENNReal) ≤ p.law (some x) from zero_le)
    _ = δ + p.law none := by
      rw [tsum_add, ENNReal.tsum_mul_right, p.law.tsum_coe, one_mul]
      simp
    _ = _ := add_comm _ _

def optionLoop (step : Nat → α → Program (Option α)) : Nat → α → Program (Option α)
  | 0, initial => .pure (some initial)
  | n+1, initial => (optionLoop step n initial).optionBind (step n)

/-- A finite adaptive loop has a pre-execution failure budget given by the
sum of its conditional step budgets. No independence assumption is needed. -/
theorem optionLoop_failure (step : Nat → α → Program (Option α))
    (δ : ENNReal) (h : ∀ k x, (step k x).law none ≤ δ) (n : Nat) (initial : α) :
    (optionLoop step n initial).law none ≤ (n : ENNReal)*δ := by
  induction n with
  | zero => simp [optionLoop]
  | succ n ih =>
    apply (optionBind_failure _ _ δ (h n)).trans
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ih le_rfl

/-- A finite adaptive loop with time-varying budgets on reachable states.
No independence or uniform bound over all values of the state type is needed. -/
theorem optionLoop_failure_reachable (step : Nat → α → Program (Option α))
    (δ : Nat → ENNReal) (n : Nat) (initial : α)
    (h : ∀ k < n, ∀ x, (optionLoop step k initial).law (some x) ≠ 0 →
      (step k x).law none ≤ δ k) :
    (optionLoop step n initial).law none ≤ ∑ k ∈ Finset.range n, δ k := by
  induction n with
  | zero => simp [optionLoop]
  | succ n ih =>
    apply (optionBind_failure_reachable _ _ (δ n) (h n (by omega))).trans
    rw [Finset.sum_range_succ]
    exact add_le_add (ih (fun k hk => h k (by omega))) le_rfl

end Stochastic.Program
