-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Lean.Elab.Tactic.Omega
@[expose] public section

namespace Stochastic.WalshSchedule
open scoped BigOperators

/-- `floor(2^k/(k+1))` shifted blocks of length `2^k`. This gives a
divergent spike-probability sum while the total elapsed time stays small
enough to violate an iterated-logarithm boundary. -/
def multiplicity (k : Nat) : Nat := 2^k / (k+1)

def length (k : Nat) : Nat := multiplicity k * 2^k

def before (k : Nat) : Nat := ∑ i ∈ Finset.range k, length i

def horizon (k : Nat) : Nat := before (k+1)

theorem enough_addresses (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      omega

theorem multiplicity_pos (k : Nat) : 0 < multiplicity k :=
  Nat.div_pos (enough_addresses k) (Nat.succ_pos k)

theorem multiplicity_le (k : Nat) : multiplicity k ≤ 2^k := Nat.div_le_self _ _

theorem multiplicity_budget (k : Nat) : multiplicity k * (k+1) ≤ 2^k :=
  Nat.div_mul_le_self _ _

theorem multiplicity_monotone (k : Nat) : multiplicity k ≤ multiplicity (k+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos (k+1))).mpr
  change multiplicity k * (k+1+1) ≤ 2^(k+1)
  calc
    _ ≤ multiplicity k * ((k+1)*2) := Nat.mul_le_mul_left _ (by omega)
    _ = (multiplicity k * (k+1))*2 := by ring
    _ ≤ (2^k)*2 := Nat.mul_le_mul_right 2 (multiplicity_budget k)
    _ = _ := (pow_succ 2 k).symm

theorem length_pos (k : Nat) : 0 < length k :=
  Nat.mul_pos (multiplicity_pos k) (Nat.two_pow_pos k)

theorem length_doubles (k : Nat) : 2 * length k ≤ length (k+1) := by
  unfold length
  rw [pow_succ]
  calc
    _ = multiplicity k * (2^k*2) := by ring
    _ ≤ multiplicity (k+1) * (2^k*2) := Nat.mul_le_mul_right _ (multiplicity_monotone k)

theorem before_succ (k : Nat) : before (k+1) = before k + length k := by
  exact Finset.sum_range_succ _ _

theorem horizon_succ (k : Nat) : horizon (k+1) = horizon k + length (k+1) :=
  before_succ (k+1)

theorem horizon_bound (k : Nat) : horizon k ≤ 2 * length k := by
  induction k with
  | zero => norm_num [horizon, before, length, multiplicity]
  | succ k ih =>
      rw [horizon_succ]
      have growth := length_doubles k
      omega

theorem before_lower (k : Nat) : k ≤ before k := by
  calc
    k = ∑ _i ∈ Finset.range k, (1 : Nat) := by simp
    _ ≤ before k := by
      apply Finset.sum_le_sum
      intro i _
      exact length_pos i

theorem horizon_lower (k : Nat) : k+1 ≤ horizon k := before_lower (k+1)

theorem horizon_scaled (k : Nat) : horizon k * (k+1) ≤ 2 * (2^k)^2 := by
  calc
    _ ≤ (2 * length k) * (k+1) := Nat.mul_le_mul_right _ (horizon_bound k)
    _ = 2 * ((multiplicity k * (k+1)) * 2^k) := by unfold length; ring
    _ ≤ 2 * (2^k * 2^k) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (multiplicity_budget k))
    _ = _ := by ring

theorem horizon_exponential (k : Nat) : horizon k ≤ 2 * 4^k := by
  calc
    _ ≤ 2 * length k := horizon_bound k
    _ ≤ 2 * (2^k * 2^k) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (multiplicity_le k))
    _ = _ := by rw [← mul_pow]; norm_num

theorem reciprocal_budget (k : Nat) : 2^k ≤ 2 * (multiplicity k * (k+1)) := by
  have remainder := Nat.mod_lt (2^k) (Nat.succ_pos k)
  have decomposition := Nat.mod_add_div (2^k) (k+1)
  have positive := multiplicity_pos k
  change 0 < 2^k / (k+1) at positive
  unfold multiplicity
  nlinarith

/-- The actual level spike probability dominates half the harmonic term;
there is no asymptotic density premise. -/
theorem probability_lower (k : Nat) :
    1 / (2 * ((k : ℝ)+1)) ≤ (multiplicity k : ℝ) / (2 : ℝ)^k := by
  have positive : (0 : ℝ) < (2 : ℝ)^k := by positivity
  apply (div_le_div_iff₀ (by positivity) positive).mpr
  have bound : (2 : ℝ)^k ≤ 2 * ((multiplicity k : ℝ) * ((k : ℝ)+1)) := by
    exact_mod_cast reciprocal_budget k
  nlinarith

end Stochastic.WalshSchedule
