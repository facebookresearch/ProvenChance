-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Gaussian
public import Stochastic.Optimization.RandomizedIterate

@[expose] public section

namespace Stochastic.Optimization.AbsoluteGaussian

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def subgradient (x : ℝ) : ℝ := if x ≤ 0 then -1 else 1

@[fun_prop] theorem subgradient_measurable : Measurable subgradient := by
  unfold subgradient
  exact measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const

theorem subgradient_square (x : ℝ) : (subgradient x)^2 ≤ 1 := by
  unfold subgradient
  split_ifs <;> norm_num

theorem subgradient_inequality (x u : ℝ) : |x|-|u| ≤ subgradient x*(x-u) := by
  unfold subgradient
  split_ifs with hx
  · rw [abs_of_nonpos hx]
    linarith [neg_abs_le u]
  · rw [abs_of_pos (lt_of_not_ge hx)]
    linarith [le_abs_self u]

/-- Absolute loss has a bounded subgradient even at its nondifferentiable
minimum. Adding an actual Gaussian oracle instantiates the continuous convex
interface with every moment and unbiasedness obligation proved. -/
noncomputable def model (variance : ℝ≥0) : ConvexKernel ℝ where
  toGradientKernel := gaussianGradient subgradient subgradient_measurable 1 (by norm_num)
    subgradient_square variance
  objective := abs
  objective_measurable := by fun_prop
  subgradient x u := by
    change |x|-|u| ≤ inner ℝ (subgradient x) (x-u)
    simpa only [Real.inner_apply] using subgradient_inequality x u

theorem model_objective (variance : ℝ≥0) : (model variance).objective = abs := rfl
theorem model_moment (variance : ℝ≥0) : (model variance).moment = 1+variance := rfl

theorem randomized_risk (variance : ℝ≥0) (η : ℝ) (hη : 0 < η) (initial : ℝ)
    (N : Nat) (hN : 0 < N) :
    (∫ x, |x| ∂(((model variance).trajectory (constantRate η hη.le)
      (Probability.pure initial)).randomPrefix N hN).measure) ≤
        initial^2/(2*(N : ℝ)*η) + (1+variance)*η/2 := by
  have hi : Integrable (fun x : ℝ => ‖x-0‖^2) (Probability.pure initial).measure := by
    change Integrable _ (Measure.dirac initial)
    exact integrable_dirac (by finiteness)
  have h := (model variance).randomized_risk η hη (Probability.pure initial) 0 hi N hN
  simpa only [model_objective, model_moment, Probability.pure_measure, integral_dirac, sub_zero,
    abs_zero, Real.norm_eq_abs, sq_abs] using h

end Stochastic.Optimization.AbsoluteGaussian
