-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Natural-power inequalities with explicit constants for variance-balanced
maximal bounds. The child coefficient grows as (3/2)^(m-1), more slowly than
the factor 2^(m-1) supplied by splitting the variance in half. -/

namespace Stochastic.PowerInequalities

noncomputable def parentCoefficient (m : Nat) : ℝ := 8^(2*m-1)
noncomputable def childCoefficient (m : Nat) : ℝ := (3/2 : ℝ)^(m-1)

theorem parentCoefficient_nonneg (m : Nat) : 0 ≤ parentCoefficient m := by
  unfold parentCoefficient
  positivity

theorem childCoefficient_nonneg (m : Nat) : 0 ≤ childCoefficient m := by
  unfold childCoefficient
  positivity

theorem eighth_power (n : Nat) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^(n+1) ≤ 8^n*a^(n+1)+(8/7 : ℝ)^n*b^(n+1) := by
  have h := (convexOn_pow (n+1)).2 (show 0 ≤ (8 : ℝ)*a by positivity)
    (show 0 ≤ (8/7 : ℝ)*b by positivity)
    (show 0 ≤ (1/8 : ℝ) by norm_num) (show 0 ≤ (7/8 : ℝ) by norm_num)
    (show (1/8 : ℝ)+7/8 = 1 by norm_num)
  simp only [smul_eq_mul] at h
  have hs : (1/8 : ℝ)*(8*a)+(7/8)*((8/7)*b) = a+b := by ring
  have ha' : (1/8 : ℝ)*(8*a)^(n+1) = 8^n*a^(n+1) := by
    rw [mul_pow,pow_succ (8 : ℝ) n]
    ring
  have hb' : (7/8 : ℝ)*((8/7)*b)^(n+1) = (8/7)^n*b^(n+1) := by
    rw [mul_pow,pow_succ (8/7 : ℝ) n]
    ring
  rwa [hs,ha',hb'] at h

theorem childCoefficient_dominates (m : Nat) (hm : 2 ≤ m) :
    (8/7 : ℝ)^(2*m-1) ≤ childCoefficient m := by
  unfold childCoefficient
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hp : 2*(m+1)-1 = (2*m-1)+2 := by omega
    have hq : m+1-1 = (m-1)+1 := by omega
    rw [hp,pow_add,hq,pow_succ]
    apply mul_le_mul ih (by norm_num) (by positivity) (by positivity)

theorem weighted_even_power (m : Nat) (hm : 2 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^(2*m) ≤ parentCoefficient m*a^(2*m)+childCoefficient m*b^(2*m) := by
  have h := eighth_power (2*m-1) a b ha hb
  have hp : 2*m-1+1 = 2*m := by omega
  rw [hp] at h
  unfold parentCoefficient
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (childCoefficient_dominates m hm) (pow_nonneg hb (2*m))))

theorem coefficient_bound (m : Nat) (hm : 2 ≤ m) :
    1+2*childCoefficient m ≤ (2 : ℝ)^m := by
  unfold childCoefficient
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hq : m+1-1 = (m-1)+1 := by omega
    rw [hq,pow_succ,pow_succ]
    have hnonneg : 0 ≤ (3/2 : ℝ)^(m-1) := by positivity
    nlinarith

end Stochastic.PowerInequalities
