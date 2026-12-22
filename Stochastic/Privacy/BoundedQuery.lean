-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Privacy.LaplaceMechanism
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section

namespace Stochastic.Privacy.BoundedQuery
open scoped BigOperators ENNReal

/-- Clipping is part of the executed query, so its range is enforced. -/
def clip (x : ℚ) : ℚ := max 0 (min 1 x)

theorem clip_nonnegative (x : ℚ) : 0 ≤ clip x := le_max_left _ _

theorem clip_le_one (x : ℚ) : clip x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

def sum {n : Nat} (data : Fin n → ℚ) : ℚ := ∑ i, clip (data i)

def mean {n : Nat} (data : Fin n → ℚ) : ℚ := sum data / n

/-- Replace-one adjacency at a fixed, public dataset length. Identical
datasets are allowed; no boundedness premise is imposed on raw records. -/
def Adjacent {n : Nat} (left right : Fin n → ℚ) : Prop :=
  ∃ i, ∀ j, j ≠ i → left j = right j

theorem sum_difference {n : Nat} (left right : Fin n → ℚ) (i : Fin n)
    (same : ∀ j, j ≠ i → left j = right j) :
    sum left - sum right = clip (left i) - clip (right i) := by
  unfold sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_single i
  · intro j _ different
    rw [same j different, sub_self]
  · simp

theorem sum_sensitivity {n : Nat} (left right : Fin n → ℚ)
    (adjacent : Adjacent left right) : |sum left - sum right| ≤ 1 := by
  obtain ⟨i, same⟩ := adjacent
  rw [sum_difference left right i same]
  apply abs_le.mpr
  constructor <;> linarith [clip_nonnegative (left i), clip_le_one (left i),
    clip_nonnegative (right i), clip_le_one (right i)]

theorem mean_sensitivity {n : Nat} (positive : 0 < n) (left right : Fin n → ℚ)
    (adjacent : Adjacent left right) : |mean left - mean right| ≤ 1 / (n : ℚ) := by
  unfold mean
  rw [← sub_div, abs_div, abs_of_pos (by exact_mod_cast positive : (0 : ℚ) < n)]
  exact div_le_div_of_nonneg_right (sum_sensitivity left right adjacent) (Nat.cast_nonneg n)

/-- This is the same pure total-output function used by the native sampler. -/
def output {n : Nat} (data : Fin n → ℚ) (b : PositiveParameter)
    (words : EntropyVector.Words 4) : Float :=
  LocationScaleQuantile.totalOutput .laplace ⟨mean data, b⟩ words

theorem mean_binary64_privacy {n : Nat} (positive : 0 < n) (left right : Fin n → ℚ)
    (adjacent : Adjacent left right) (b : PositiveParameter) (s : Set Float) :
    (LocationScaleQuantile.totalProgram .laplace ⟨mean left, b⟩).law.toMeasure s ≤
      ENNReal.ofReal (Real.exp ((1 / (n : ℝ)) / (b.value : ℝ))) *
        (LocationScaleQuantile.totalProgram .laplace ⟨mean right, b⟩).law.toMeasure s +
      (1 + ENNReal.ofReal (Real.exp ((1 / (n : ℝ)) / (b.value : ℝ)))) *
        ENNReal.ofReal (1 / 2^128) := by
  apply Laplace.binary64_bound
  have converted : ((|mean left - mean right| : ℚ) : ℝ) ≤
      ((1 / (n : ℚ) : ℚ) : ℝ) :=
    Rat.cast_le.mpr (mean_sensitivity positive left right adjacent)
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast] using converted

end Stochastic.Privacy.BoundedQuery
