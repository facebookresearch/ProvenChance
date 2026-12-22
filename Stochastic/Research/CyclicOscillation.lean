-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.CyclicMax
@[expose] public section

namespace Stochastic.CyclicMax
open RademacherMenshov

noncomputable def prefixPeak (x : Nat → ℝ) (p : Nat) : ℝ :=
  (Finset.range (p + 1)).sup' (by simp) (fun k => (prefixSum x k)^2)

noncomputable def rotatedPeak (x : Nat → ℝ) (p offset : Nat) : ℝ :=
  (Finset.range (p + 1)).sup' (by simp) (fun k => (blockSum x offset k)^2)

theorem prefix_square_le_peak (x : Nat → ℝ) (p k : Nat) (bound : k ≤ p) :
    (prefixSum x k)^2 ≤ prefixPeak x p :=
  Finset.le_sup' (fun k => (prefixSum x k)^2) (Finset.mem_range.mpr (by omega))

theorem rotated_square_le_peak (x : Nat → ℝ) (p offset k : Nat) (bound : k ≤ p) :
    (blockSum x offset k)^2 ≤ rotatedPeak x p offset :=
  Finset.le_sup' (fun k => (blockSum x offset k)^2) (Finset.mem_range.mpr (by omega))

theorem prefixPeak_nonnegative (x : Nat → ℝ) (p : Nat) : 0 ≤ prefixPeak x p :=
  (sq_nonneg _).trans (prefix_square_le_peak x p 0 (Nat.zero_le p))

theorem rotatedPeak_nonnegative (x : Nat → ℝ) (p offset : Nat) : 0 ≤ rotatedPeak x p offset :=
  (sq_nonneg _).trans (rotated_square_le_peak x p offset 0 (Nat.zero_le p))

/-- Reduction modulo one zero-sum period suffices for every endpoint used by
a full-period rotated progression. -/
theorem prefix_square_two_periods (x : Nat → ℝ) (p : Nat)
    (periodic : ∀ i, x (i + p) = x i) (zero : prefixSum x p = 0)
    (k : Nat) (bound : k ≤ 2 * p) : (prefixSum x k)^2 ≤ prefixPeak x p := by
  by_cases within : k ≤ p
  · exact prefix_square_le_peak x p k within
  · have identity : k = (k - p) + p := by omega
    rw [identity, prefixSum_periodic x p periodic zero]
    exact prefix_square_le_peak x p (k - p) (by omega)

/-- Every rotation has at most four times the original squared maximal
prefix. The proof is finite and uses no number-theoretic assumption. -/
theorem rotation_peak_upper (x : Nat → ℝ) (p : Nat)
    (periodic : ∀ i, x (i + p) = x i) (zero : prefixSum x p = 0)
    (offset : Nat) (bound : offset < p) : rotatedPeak x p offset ≤ 4 * prefixPeak x p := by
  unfold rotatedPeak
  apply Finset.sup'_le
  intro k hk
  have length : k ≤ p := by exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [shift_eq]
  have left := prefix_square_two_periods x p periodic zero (offset + k) (by omega)
  have right := prefix_square_le_peak x p offset (Nat.le_of_lt bound)
  nlinarith [sq_nonneg (prefixSum x (offset + k) + prefixSum x offset)]

/-- Every rotation retains at least a quarter of the squared maximal prefix.
Together with the upper bound this mechanizes the cyclic-oscillation
reduction; it does not determine the growth rate of the affine constant. -/
theorem rotation_peak_lower (x : Nat → ℝ) (p : Nat)
    (periodic : ∀ i, x (i + p) = x i) (zero : prefixSum x p = 0)
    (offset : Nat) (bound : offset < p) : prefixPeak x p ≤ 4 * rotatedPeak x p offset := by
  unfold prefixPeak
  apply Finset.sup'_le
  intro t ht
  have length : t ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  obtain ⟨k, hk, large⟩ := rotation_lower x p periodic zero offset t bound length
  have nonnegative : 0 ≤ |prefixSum x t| / 2 := div_nonneg (abs_nonneg _) (by norm_num)
  have squared := pow_le_pow_left₀ nonnegative large 2
  simp only [div_pow, sq_abs] at squared
  have upper := rotated_square_le_peak x p offset k hk
  norm_num at squared
  nlinarith

theorem rotation_peak_comparison (x : Nat → ℝ) (p : Nat)
    (periodic : ∀ i, x (i + p) = x i) (zero : prefixSum x p = 0)
    (offset : Nat) (bound : offset < p) :
    prefixPeak x p / 4 ≤ rotatedPeak x p offset ∧
      rotatedPeak x p offset ≤ 4 * prefixPeak x p := by
  constructor
  · have lower := rotation_peak_lower x p periodic zero offset bound
    linarith
  · exact rotation_peak_upper x p periodic zero offset bound

end Stochastic.CyclicMax
