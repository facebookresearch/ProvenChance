-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Expectation
public import Mathlib.MeasureTheory.Order.Group.Lattice
@[expose] public section

namespace Stochastic.IntegerTailMoment
open MeasureTheory
open scoped BigOperators

noncomputable def majorant (B : Nat) (x : ℝ) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range B, if (k : ℝ) < x then 2 * k + 1 else 0

theorem sum_odds (B : Nat) : (∑ k ∈ Finset.range B, (2 * k + 1 : ℝ)) = (B : ℝ)^2 := by
  induction B with
  | zero => simp
  | succ B ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem majorant_nonnegative (B : Nat) (x : ℝ) : 0 ≤ majorant B x := by
  classical
  apply Finset.sum_nonneg
  intro k _
  split
  · positivity
  · exact le_rfl

/-- Squared observations are bounded by a finite sum of integer-threshold
tail indicators. The result includes zero and exact integer observations. -/
theorem squared_le_majorant (B : Nat) (x : ℝ) (nonnegative : 0 ≤ x) (bounded : x ≤ B) :
    x^2 ≤ majorant B x := by
  classical
  induction B with
  | zero =>
      have zero : x = 0 := le_antisymm (by simpa using bounded) nonnegative
      simp [zero, majorant]
  | succ B ih =>
    by_cases previous : x ≤ B
    · have last : (0 : ℝ) ≤ if (B : ℝ) < x then (2 * (B : ℝ) + 1) else 0 := by
        split
        · positivity
        · exact le_rfl
      exact (ih previous).trans (by
        simp only [majorant, Finset.sum_range_succ]
        exact le_add_of_nonneg_right last)
    · have above : (B : ℝ) < x := lt_of_not_ge previous
      have old : majorant B x = (B : ℝ)^2 := by
        rw [← sum_odds]
        apply Finset.sum_congr rfl
        intro k member
        have smaller : (k : ℝ) < B := by exact_mod_cast Finset.mem_range.mp member
        exact ite_eq_left (smaller.trans above)
      have next : x^2 ≤ ((B + 1 : Nat) : ℝ)^2 := pow_le_pow_left₀ nonnegative bounded 2
      rw [majorant, Finset.sum_range_succ]
      change x^2 ≤ majorant B x + (if (B : ℝ) < x then (2 * (B : ℝ) + 1) else 0)
      rw [old, ite_eq_left above]
      push_cast at next
      nlinarith

/-- A finite program's exact second moment is controlled by the probabilities
of its integer-threshold tails; no independence premise is needed. -/
theorem program_second_moment_le {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (program : Program Ω) (B : Nat) (X : Ω → ℝ) (measurable : Measurable X)
    (nonnegative : ∀ value, 0 ≤ X value) (bounded : ∀ value, X value ≤ B) :
    program.expect (fun value => X value^2) ≤
      ∑ k ∈ Finset.range B, (2 * k + 1 : ℝ) * program.law.toMeasure.real {value | (k : ℝ) < X value} := by
  classical
  have point (value : Ω) := squared_le_majorant B (X value) (nonnegative value) (bounded value)
  have bound := program.expect_mono point
  have expectation (k : Nat) :
      program.expect (fun value => if (k : ℝ) < X value then (1 : ℝ) else 0) =
        program.law.toMeasure.real {value | (k : ℝ) < X value} := by
    have equality : (fun value => if (k : ℝ) < X value then (1 : ℝ) else 0) =
        {value | (k : ℝ) < X value}.indicator (fun _ => (1 : ℝ)) := by
      funext value
      rfl
    rw [equality, Program.expect_eq_integral,
      integral_indicator_const (1 : ℝ) (measurableSet_lt measurable_const measurable)]
    simp only [smul_eq_mul, mul_one]
  have formula : program.expect (majorant B ∘ X) =
      ∑ k ∈ Finset.range B, (2 * k + 1 : ℝ) * program.law.toMeasure.real {value | (k : ℝ) < X value} := by
    simp only [majorant, Function.comp_def]
    rw [Program.expect_sum]
    apply Finset.sum_congr rfl
    intro k _
    have weighted : (fun value => if (k : ℝ) < X value then (2 * k + 1 : ℝ) else 0) =
        fun value => (2 * k + 1 : ℝ) * (if (k : ℝ) < X value then 1 else 0) := by
      funext value
      split <;> simp
    rw [weighted, Program.expect_mul, expectation]
  exact bound.trans_eq formula

end Stochastic.IntegerTailMoment
