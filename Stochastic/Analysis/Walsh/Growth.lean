-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.Walsh.Schedule
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section

namespace Stochastic.WalshGrowth
open Real

/-- A positive version of the LIL normalization at small times. It
dominates the ordinary shifted iterated-logarithm normalization. -/
noncomputable def width (n : Nat) : ℝ :=
  Real.sqrt ((n : ℝ) * max 1 (Real.log (Real.log ((n : ℝ)+16))))

theorem width_nonneg (n : Nat) : 0 ≤ width n := Real.sqrt_nonneg _

theorem width_square (n : Nat) :
    width n ^ 2 = (n : ℝ) * max 1 (Real.log (Real.log ((n : ℝ)+16))) := by
  apply Real.sq_sqrt
  exact mul_nonneg (Nat.cast_nonneg n) (le_trans (by norm_num) (le_max_left _ _))

theorem log_sqrt_bound {x : ℝ} (positive : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have log_square : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc
      _ = Real.log (Real.sqrt x ^ 2) := congrArg Real.log (Real.sq_sqrt positive.le).symm
      _ = _ := by rw [Real.log_pow]; norm_num
  have upper := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr positive)
  rw [log_square]
  linarith

theorem loglog_upper {k n : Nat} (elapsed : n ≤ WalshSchedule.horizon k) :
    Real.log (Real.log ((n : ℝ)+16)) ≤ Real.log (20 * ((k : ℝ)+1)) := by
  have horizon : (WalshSchedule.horizon k : ℝ) ≤ 2 * (4 : ℝ)^k := by
    exact_mod_cast WalshSchedule.horizon_exponential k
  have elapsed_real : (n : ℝ) ≤ (WalshSchedule.horizon k : ℝ) := by exact_mod_cast elapsed
  have at_least : (1 : ℝ) ≤ (4 : ℝ)^k := by
    have natural : 1 ≤ (4 : Nat)^k := by change 0 < (4 : Nat)^k; positivity
    exact_mod_cast natural
  have bound : (n : ℝ)+16 ≤ 18 * (4 : ℝ)^k := by nlinarith
  have logs := Real.log_le_log (by positivity : 0 < (n : ℝ)+16) bound
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at logs
  have eighteen : Real.log 18 ≤ 17 := by
    have upper := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 18)
    linarith
  have four : Real.log 4 ≤ 3 := by
    have upper := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have k_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have combined : Real.log ((n : ℝ)+16) ≤ 20 * ((k : ℝ)+1) := by nlinarith
  exact Real.log_le_log (Real.log_pos (by have := Nat.cast_nonneg (α := ℝ) n; linarith)) combined

theorem max_loglog_upper {k n : Nat} (elapsed : n ≤ WalshSchedule.horizon k) :
    max 1 (Real.log (Real.log ((n : ℝ)+16))) ≤ 2 * Real.sqrt (20 * ((k : ℝ)+1)) := by
  apply max_le
  · have root : 1 ≤ Real.sqrt (20 * ((k : ℝ)+1)) := by
      apply Real.one_le_sqrt.mpr
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    linarith
  · exact (loglog_upper elapsed).trans (log_sqrt_bound (by positivity))

theorem width_scaled {k n : Nat} (elapsed : n ≤ WalshSchedule.horizon k) :
    width n ^ 2 * ((k : ℝ)+1) ≤
      4 * ((2 : ℝ)^k)^2 * Real.sqrt (20 * ((k : ℝ)+1)) := by
  have elapsed_real : (n : ℝ) ≤ (WalshSchedule.horizon k : ℝ) := by exact_mod_cast elapsed
  have horizon : (WalshSchedule.horizon k : ℝ) * ((k : ℝ)+1) ≤ 2 * ((2 : ℝ)^k)^2 := by
    exact_mod_cast WalshSchedule.horizon_scaled k
  have width_bound : width n ^ 2 ≤ 2 * (WalshSchedule.horizon k : ℝ) *
      Real.sqrt (20 * ((k : ℝ)+1)) := by
    calc
      _ = (n : ℝ) * max 1 (Real.log (Real.log ((n : ℝ)+16))) := width_square n
      _ ≤ (n : ℝ) * (2 * Real.sqrt (20 * ((k : ℝ)+1))) :=
        mul_le_mul_of_nonneg_left (max_loglog_upper elapsed) (Nat.cast_nonneg n)
      _ ≤ (WalshSchedule.horizon k : ℝ) * (2 * Real.sqrt (20 * ((k : ℝ)+1))) :=
        mul_le_mul_of_nonneg_right elapsed_real (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (2 * (WalshSchedule.horizon k : ℝ) * Real.sqrt (20 * ((k : ℝ)+1))) * ((k : ℝ)+1) :=
      mul_le_mul_of_nonneg_right width_bound (by positivity)
    _ = 2 * ((WalshSchedule.horizon k : ℝ) * ((k : ℝ)+1)) * Real.sqrt (20 * ((k : ℝ)+1)) := by ring
    _ ≤ 2 * (2 * ((2 : ℝ)^k)^2) * Real.sqrt (20 * ((k : ℝ)+1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left horizon (by norm_num)) (by positivity)
    _ = _ := by ring

theorem sqrt_small (C : ℝ) (k : Nat) (large : 5120 * C^4 < (k : ℝ)+1) :
    16 * C^2 * Real.sqrt (20 * ((k : ℝ)+1)) < (k : ℝ)+1 := by
  have positive : (0 : ℝ) < (k : ℝ)+1 := by positivity
  have square : (16 * C^2 * Real.sqrt (20 * ((k : ℝ)+1)))^2 =
      5120 * C^4 * ((k : ℝ)+1) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have gap := mul_lt_mul_of_pos_right large positive
  rw [← square] at gap
  have nonnegative : 0 ≤ 16 * C^2 * Real.sqrt (20 * ((k : ℝ)+1)) := by positivity
  nlinarith

/-- Every checkpoint through level `k` lies below half the level's spike
magnitude in any fixed multiple of the LIL width, once `k` is large. -/
theorem width_small (C : ℝ) (nonnegative : 0 ≤ C) {k n : Nat}
    (elapsed : n ≤ WalshSchedule.horizon k) (large : 5120 * C^4 < (k : ℝ)+1) :
    2 * C * width n < (2 : ℝ)^k := by
  have positive : (0 : ℝ) < (k : ℝ)+1 := by positivity
  have power : (0 : ℝ) < (2 : ℝ)^k := by positivity
  have strict : (2 * C * width n)^2 * ((k : ℝ)+1) < ((2 : ℝ)^k)^2 * ((k : ℝ)+1) := by
    calc
      _ = 4 * C^2 * (width n ^ 2 * ((k : ℝ)+1)) := by ring
      _ ≤ 4 * C^2 * (4 * ((2 : ℝ)^k)^2 * Real.sqrt (20 * ((k : ℝ)+1))) :=
        mul_le_mul_of_nonneg_left (width_scaled elapsed) (by positivity)
      _ = ((2 : ℝ)^k)^2 * (16 * C^2 * Real.sqrt (20 * ((k : ℝ)+1))) := by ring
      _ < _ := mul_lt_mul_of_pos_left (sqrt_small C k large) (sq_pos_of_pos power)
  have square := (mul_lt_mul_iff_of_pos_right positive).mp strict
  have product_nonnegative : 0 ≤ 2 * C * width n :=
    mul_nonneg (mul_nonneg (by norm_num) nonnegative) (width_nonneg n)
  nlinarith

theorem cutoff (C : ℝ) (nonnegative : 0 ≤ C) :
    ∃ K : Nat, ∀ k, K ≤ k → ∀ n, n ≤ WalshSchedule.horizon k →
      2 * C * width n < (2 : ℝ)^k := by
  obtain ⟨K, bound⟩ := exists_nat_gt (5120 * C^4)
  refine ⟨K, ?_⟩
  intro k ordered n elapsed
  have ordered_real : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast ordered
  exact width_small C nonnegative elapsed (by linarith)

theorem ordinary_width_le (n : Nat) :
    Real.sqrt ((n : ℝ) * Real.log (Real.log ((n : ℝ)+16))) ≤ width n := by
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg n)

end Stochastic.WalshGrowth
