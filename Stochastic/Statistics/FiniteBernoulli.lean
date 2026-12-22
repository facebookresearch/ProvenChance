-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.FiniteMomentTail
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

namespace Stochastic.FiniteBernoulli
open MeasureTheory ProbabilityTheory
open scoped BigOperators

def value (bit : Bool) : ℚ := if bit then 1 else 0

noncomputable def realValue (bit : Bool) : ℝ := if bit then 1 else 0

theorem value_cast (bit : Bool) : (value bit : ℝ) = realValue bit := by
  cases bit <;> norm_num [value, realValue]

theorem value_nonnegative (bit : Bool) : 0 ≤ value bit := by
  cases bit <;> norm_num [value]

theorem value_le_one (bit : Bool) : value bit ≤ 1 := by
  cases bit <;> norm_num [value]

theorem realValue_bounds (bit : Bool) : 0 ≤ realValue bit ∧ realValue bit ≤ 1 := by
  cases bit <;> norm_num [realValue]

theorem centered_square (bit : Bool) (p : ℝ) :
    (realValue bit - p)^2 = (1 - 2*p)*realValue bit + p^2 := by
  cases bit <;> simp only [realValue, Bool.false_eq_true, ↓reduceIte] <;> ring

def count {N : Nat} (bits : Fin N → Bool) : ℚ := ∑ i, value (bits i)

noncomputable def centeredCount {Ω : Type*} {N : Nat}
    (bits : Fin N → Ω → Bool) (p : ℝ) (sample : Ω) : ℝ :=
  ∑ i, (realValue (bits i sample) - p)

theorem centeredCount_eq {Ω : Type*} {N : Nat}
    (bits : Fin N → Ω → Bool) (p : ℝ) (sample : Ω) :
    centeredCount bits p sample = (count (fun i => bits i sample) : ℝ) - N*p := by
  simp only [centeredCount, count, Rat.cast_sum, value_cast, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

@[fun_prop] theorem measurable_centeredCount {Ω : Type*} [MeasurableSpace Ω] {N : Nat}
    (bits : Fin N → Ω → Bool) (measurable : ∀ i, Measurable (bits i)) (p : ℝ) :
    Measurable (centeredCount bits p) :=
  Finset.measurable_sum _ (fun i _ =>
    ((Measurable.of_discrete (f := realValue)).comp (measurable i)).sub_const p)

/-- Pairwise independence suffices for the exact variance of a Bernoulli
count. Higher joint independence and conditional freshness are not required. -/
theorem second_moment {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N : Nat} (program : Program Ω) (bits : Fin N → Ω → Bool)
    (measurable : ∀ i, Measurable (bits i)) (p : ℝ)
    (mean : ∀ i, program.expect (fun sample => realValue (bits i sample)) = p)
    (independent : Pairwise (fun i j => IndepFun (bits i) (bits j) program.law.toMeasure)) :
    program.expect (fun sample => centeredCount bits p sample^2) = N*p*(1-p) := by
  let X (i : Fin N) (sample : Ω) : ℝ := realValue (bits i sample) - p
  have measurable_X (i : Fin N) : Measurable (X i) :=
    ((Measurable.of_discrete (f := realValue)).comp (measurable i)).sub_const p
  have mean_X (i : Fin N) : program.expect (X i) = 0 := by
    simp only [X, Program.expect_sub, mean, Program.expect_const, sub_self]
  have second_X (i : Fin N) : program.expect (fun sample => X i sample^2) = p*(1-p) := by
    simp only [X, centered_square, Program.expect_add, Program.expect_mul, mean, Program.expect_const]
    ring
  have lp (i : Fin N) : MemLp (X i) 2 program.law.toMeasure := by
    apply MemLp.of_bound (measurable_X i).aestronglyMeasurable (1 + |p|)
    exact Filter.Eventually.of_forall (fun sample => by
      change ‖realValue (bits i sample) - p‖ ≤ 1 + |p|
      rw [Real.norm_eq_abs]
      have bounds := realValue_bounds (bits i sample)
      have triangle := abs_sub_le (realValue (bits i sample)) 0 p
      simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg bounds.1] at triangle
      linarith)
  have variance_X (i : Fin N) : variance (X i) program.law.toMeasure = p*(1-p) := by
    rw [variance_eq_integral (measurable_X i).aemeasurable]
    have zero : (∫ sample, X i sample ∂program.law.toMeasure) = 0 := by
      rw [← Program.expect_eq_integral, mean_X]
    rw [zero]
    simp only [sub_zero]
    exact (Program.expect_eq_integral _ _).symm.trans (second_X i)
  have sum_variance := IndepFun.variance_sum (s := Finset.univ) (X := X)
    (μ := program.law.toMeasure) (fun i _ => lp i)
    (fun i _ j _ different =>
      (independent different).comp (Measurable.of_discrete (f := fun b => realValue b - p))
        (Measurable.of_discrete (f := fun b => realValue b - p)))
  have sum_eq : (∑ i, X i) = centeredCount bits p := by
    funext sample
    simp only [Finset.sum_apply, X, centeredCount]
  rw [sum_eq] at sum_variance
  have zero : (∫ sample, centeredCount bits p sample ∂program.law.toMeasure) = 0 := by
    rw [← Program.expect_eq_integral]
    change program.expect (fun sample => ∑ i, X i sample) = 0
    rw [Program.expect_sum]
    simp only [mean_X, Finset.sum_const_zero]
  rw [Program.expect_eq_integral]
  have formula := variance_eq_integral (μ := program.law.toMeasure)
    (measurable_centeredCount bits measurable p).aemeasurable
  rw [zero] at formula
  simp only [sub_zero] at formula
  rw [← formula, sum_variance]
  simp only [variance_X, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Stochastic.FiniteBernoulli
