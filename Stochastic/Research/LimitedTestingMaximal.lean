-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Research.LimitedTesting
public import Stochastic.Statistics.LimitedMaximal

@[expose] public section

namespace Stochastic.LimitedTesting

open MeasureTheory ProbabilityTheory RademacherMenshov
open scoped BigOperators

theorem MeanOnlyNull.centered_four_wise {mu : ℝ} {P : Measure (Nat → ℝ)}
    (hP : MeanOnlyNull 4 mu P) :
    LimitedMaximal.CenteredFourWise (fun i omega => omega i - mu) P := by
  let := hP.probability
  constructor
  · intro t select hinj ht
    simpa only [Function.comp_def, Pi.sub_def] using
      (hP.independent t select hinj ht).comp (fun _ (value : ℝ) => value-mu)
        (fun _ => measurable_id.sub measurable_const)
  · intro i
    simpa only [Pi.sub_def] using
      (hP.square_integrable_coordinate i).sub (memLp_const mu)
  · intro i
    rw [integral_sub (hP.integrable_coordinate i) (integrable_const mu),
      hP.coordinate_mean i, integral_const]
    simp

theorem MeanOnlyNull.centered_second_moment_le {k : Nat} {mu : ℝ}
    {P : Measure (Nat → ℝ)} (hP : MeanOnlyNull k mu P) (i : Nat) :
    (∫ omega, (omega i-mu)^2 ∂P) ≤ mu*(1-mu) := by
  let := hP.probability
  have h := variance_le_sub_mul_sub (hP.bounded i) (measurable_pi_apply i).aemeasurable
  rw [variance_eq_integral (measurable_pi_apply i).aemeasurable, hP.coordinate_mean i] at h
  simpa only [sub_zero, mul_comm] using h

/-- A usable boundary over the canonical null uses the known null mean and
the unit range, with no population-variance oracle. -/
theorem MeanOnlyNull.maximal_tail {mu : ℝ} {P : Measure (Nat → ℝ)}
    (hP : MeanOnlyNull 4 mu P) (length : Nat) (t : ℝ) (ht : 0 < t) :
    P.real {omega | ∃ n : Nat, n ≤ length ∧
      t ≤ |blockSum (fun i => omega i-mu) 0 n|} ≤ 66*(length : ℝ)*mu*(1-mu)/t^2 := by
  have hs : blockSum (fun i => ∫ omega, (omega i-mu)^2 ∂P) 0 length ≤
      (length : ℝ)*mu*(1-mu) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range length, mu*(1-mu) :=
        Finset.sum_le_sum (fun i _ => hP.centered_second_moment_le (0+i))
      _ = _ := by simp [mul_assoc]
  apply (LimitedMaximal.maximal_tail hP.centered_four_wise 0 length t ht).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  nlinarith

end Stochastic.LimitedTesting
