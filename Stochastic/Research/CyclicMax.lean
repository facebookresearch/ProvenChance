-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.Menshov

@[expose] public section

/-! The cyclic-shift step in the quadratic-character counterexample to a
universal constant in frontier A4. The number-theoretic existence of large
prime Legendre sums is a separately cited theorem, not an axiom of this library. -/

namespace Stochastic.CyclicMax

open RademacherMenshov

noncomputable def prefixSum (x : Nat → ℝ) (n : Nat) : ℝ := blockSum x 0 n

theorem prefixSum_succ (x : Nat → ℝ) (n : Nat) : prefixSum x (n+1) = prefixSum x n + x n := by
  simp [prefixSum, blockSum, Finset.sum_range_succ]

theorem shift_eq (x : Nat → ℝ) (offset length : Nat) :
    blockSum x offset length = prefixSum x (offset+length) - prefixSum x offset := by
  have h := blockSum_add x 0 offset length
  simp only [Nat.zero_add] at h
  change prefixSum x (offset+length) = prefixSum x offset + blockSum x offset length at h
  linarith

theorem prefixSum_periodic (x : Nat → ℝ) (p : Nat)
    (hperiod : ∀ i, x (i+p) = x i) (hzero : prefixSum x p = 0) (n : Nat) :
    prefixSum x (n+p) = prefixSum x n := by
  induction n with
  | zero => simpa [prefixSum] using hzero
  | succ n ih =>
    rw [show n+1+p = (n+p)+1 by omega, prefixSum_succ, ih, hperiod, prefixSum_succ]

/-- Every cyclic shift has a prefix at least half as large as any prefix of
the original zero-sum period. This applies to every shift, so averaging over
uniform offsets does not wash out a large character sum. -/
theorem rotation_lower (x : Nat → ℝ) (p : Nat)
    (hperiod : ∀ i, x (i+p) = x i) (hzero : prefixSum x p = 0)
    (offset t : Nat) (hoffset : offset < p) (ht : t ≤ p) :
    ∃ k : Nat, k ≤ p ∧ |prefixSum x t| / 2 ≤ |blockSum x offset k| := by
  have hback : blockSum x offset (p-offset) = -prefixSum x offset := by
    rw [shift_eq, show offset+(p-offset) = p by omega, hzero]
    ring
  have htarget : ∃ k : Nat, k ≤ p ∧
      blockSum x offset k = prefixSum x t - prefixSum x offset := by
    by_cases h : offset ≤ t
    · refine ⟨t-offset, by omega, ?_⟩
      rw [shift_eq, show offset+(t-offset) = t by omega]
    · refine ⟨p+t-offset, by omega, ?_⟩
      rw [shift_eq, show offset+(p+t-offset) = t+p by omega,
        prefixSum_periodic x p hperiod hzero]
  obtain ⟨k, hk, hvalue⟩ := htarget
  have htriangle : |prefixSum x t| ≤ |blockSum x offset k| + |blockSum x offset (p-offset)| := by
    rw [hvalue, hback]
    simpa only [sub_zero, abs_neg] using abs_sub_le (prefixSum x t) (prefixSum x offset) 0
  by_cases h : |prefixSum x t| / 2 ≤ |blockSum x offset k|
  · exact ⟨k, hk, h⟩
  · refine ⟨p-offset, by omega, ?_⟩
    linarith

end Stochastic.CyclicMax
