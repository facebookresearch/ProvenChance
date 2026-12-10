-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Convergence
public import Stochastic.Optimization.Nonconvex
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace Stochastic.Optimization

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

theorem gaussian_second_moment (mean : ℝ) (variance : ℝ≥0) :
    (∫ x, ‖x‖^2 ∂gaussianReal mean variance) = mean^2+variance := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := mean) (v := variance) 2)
  simp only [variance_id_gaussianReal, integral_id_gaussianReal, Pi.pow_apply, id_eq] at h
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

/-- Any bounded measurable scalar gradient has a genuine continuous Gaussian
oracle. The variance can be zero, in which case the law is a Dirac measure. -/
noncomputable def gaussianGradient (gradient : ℝ → ℝ) (hg : Measurable gradient)
    (G : ℝ) (hG : 0 ≤ G) (hbound : ∀ x, (gradient x)^2 ≤ G)
    (variance : ℝ≥0) : GradientKernel ℝ where
  gradient := gradient
  gradient_measurable := hg
  oracle n := Transition.normal (fun h => gradient (current n h)) (fun _ => variance)
    (hg.comp (measurable_pi_apply _)) measurable_const
  moment := G+variance
  moment_nonneg := add_nonneg hG variance.coe_nonneg
  integrable n h := by
    change Integrable id (gaussianReal (gradient (current n h)) variance)
    exact (memLp_id_gaussianReal 1).integrable (by norm_num)
  square_integrable n h := by
    change Integrable (fun g => ‖g‖^2) (gaussianReal (gradient (current n h)) variance)
    simpa only [id_eq] using (memLp_id_gaussianReal 2).norm.integrable_sq
  unbiased n h := by
    change (∫ g, g ∂gaussianReal (gradient (current n h)) variance) = _
    exact integral_id_gaussianReal
  second_moment n h := by
    change (∫ g, ‖g‖^2 ∂gaussianReal (gradient (current n h)) variance) ≤ _
    rw [gaussian_second_moment]
    linarith [hbound (current n h)]

namespace GaussianOptimization

noncomputable def model (variance : ℝ≥0) : SmoothKernel ℝ where
  toGradientKernel := gaussianGradient Nonconvex.gradient (by unfold Nonconvex.gradient; fun_prop)
    1 (by norm_num) Nonconvex.gradient_sq_le variance
  objective := Nonconvex.objective
  gradient_correct x := by
    change HasFDerivAt Nonconvex.objective (innerSL ℝ (Nonconvex.gradient x)) x
    apply hasFDerivAt_iff_hasDerivAt.mpr
    simpa only [innerSL_apply_apply, Real.inner_apply, mul_one] using Nonconvex.objective_hasDerivAt x
  lipschitz := 2
  lipschitz_nonneg := by norm_num
  lower := 0
  bounded_below := Nonconvex.objective_nonneg
  smooth x y := by
    change Nonconvex.objective y ≤ Nonconvex.objective x + inner ℝ (Nonconvex.gradient x) (y-x) +
      2/2*‖y-x‖^2
    simpa only [Real.inner_apply, Real.norm_eq_abs, sq_abs, div_self (by norm_num : (2 : ℝ) ≠ 0),
      one_mul] using Nonconvex.smooth_descent x y

theorem model_gradient (variance : ℝ≥0) : (model variance).gradient = Nonconvex.gradient := rfl

def first (n : Nat) (h : History ℝ n) : ℝ := h ⟨0, by simp⟩

noncomputable def adaptiveDenominator (n : Nat) (h : History ℝ n) : ℝ :=
  1+min 1 |current n h-first n h|

theorem adaptiveDenominator_bounds (n : Nat) (h : History ℝ n) :
    1 ≤ adaptiveDenominator n h ∧ adaptiveDenominator n h ≤ 2 := by
  have hl : 0 ≤ min (1 : ℝ) |current n h-first n h| := le_min (by norm_num) (abs_nonneg _)
  have hu : min (1 : ℝ) |current n h-first n h| ≤ 1 := min_le_left _ _
  unfold adaptiveDenominator
  constructor <;> linarith

/-- The step size responds to the displacement from the first observed
state. Clipping leaves it between one-half and all of the harmonic schedule. -/
noncomputable def historyRate (η : ℝ) (hη : 0 ≤ η) : LearningRate ℝ where
  value n h := η / (((n : ℝ)+1)*adaptiveDenominator n h)
  measurable n := by unfold adaptiveDenominator current first; fun_prop
  nonneg n h := div_nonneg hη (mul_nonneg (by positivity)
    (le_trans (by norm_num) (adaptiveDenominator_bounds n h).1))

theorem historyRate_bounds (η : ℝ) (hη : 0 ≤ η) (n : Nat) (h : History ℝ n) :
    η/(2*((n : ℝ)+1)) ≤ (historyRate η hη).value n h ∧
      (historyRate η hη).value n h ≤ η/((n : ℝ)+1) := by
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have hden := adaptiveDenominator_bounds n h
  have hp : 0 < ((n : ℝ)+1)*adaptiveDenominator n h := mul_pos hn (by linarith)
  constructor
  · exact div_le_div_of_nonneg_left hη hp (by nlinarith)
  · exact div_le_div_of_nonneg_left hη hn (by nlinarith)

theorem historyRate_bounded (η : ℝ) (hη : 0 ≤ η) : (historyRate η hη).Bounded := by
  intro n
  exact ⟨η/((n : ℝ)+1), div_nonneg hη (by positivity),
    fun h => (historyRate_bounds η hη n h).2⟩

theorem harmonic_square_summable (η : ℝ) : Summable (fun n : Nat => (η/((n : ℝ)+1))^2) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : Nat)))
  exact (h.mul_left (η^2)).congr (fun n => by
    simp only [Nat.cast_add, Nat.cast_one, div_pow, mul_one_div])

theorem historyRate_nonsummable (η : ℝ) (hη : 0 < η) (path : Nat → ℝ) :
    ¬ Summable (fun n => (historyRate η hη.le).value n (Trajectory.take n path)) := by
  intro hs
  have hl : Summable (fun n : Nat => η/(2*((n : ℝ)+1))) :=
    hs.of_nonneg_of_le (fun n => by positivity)
      (fun n => (historyRate_bounds η hη.le n _).1)
  have hh : Summable (fun n : Nat => 1/((n : ℝ)+1)) :=
    (hl.mul_left (2/η)).congr (fun n => by field_simp)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using hh

noncomputable def squareBudget (η : ℝ) : ℝ := ∑' n : Nat, (η/((n : ℝ)+1))^2

theorem energy_budget (variance : ℝ≥0) (η : ℝ) (hη : 0 ≤ η)
    (initial : Probability ℝ) (N : Nat) :
    (∑ n ∈ Finset.range N, (model variance).energy (historyRate η hη) initial n) ≤ squareBudget η := by
  have he (n : Nat) : (model variance).energy (historyRate η hη) initial n ≤
      (η/((n : ℝ)+1))^2 := by
    have hi := (historyRate η hη).square_integrable (historyRate_bounded η hη) n
      ((model variance).historyLaw (historyRate η hη) initial n)
    have hp (h : History ℝ n) : ((historyRate η hη).value n h)^2 ≤ (η/((n : ℝ)+1))^2 := by
      have hr := historyRate_bounds η hη n h
      have hn := (historyRate η hη).nonneg n h
      nlinarith
    have h := integral_mono hi (integrable_const _) hp
    simpa only [GradientKernel.energy, integral_const, probReal_univ, one_smul] using h
  exact (Finset.sum_le_sum (fun n _ => he n)).trans
    ((harmonic_square_summable η).sum_le_tsum (Finset.range N) (fun n _ => sq_nonneg _))

/-- A continuous Gaussian oracle and an actual history-dependent schedule
instantiate the almost-sure stationarity theorem without a variance or
learning-rate hypothesis left for the user to prove. -/
theorem ae_stationarity (variance : ℝ≥0) (η : ℝ) (hη : 0 < η) (initial : ℝ) :
    ∀ᵐ path ∂((model variance).trajectory (historyRate η hη.le) (Probability.pure initial)).law,
      ∀ ε : ℝ, 0 < ε → ∀ N : Nat, ∃ n ≥ N, ‖Nonconvex.gradient (path n)‖^2 < ε := by
  have hi : Integrable (fun x : ℝ => ‖x-initial‖^2) (Probability.pure initial).measure := by
    change Integrable _ (Measure.dirac initial)
    exact integrable_dirac (by finiteness)
  have h := (model variance).ae_arbitrarily_late_stationary (historyRate η hη.le)
    (historyRate_bounded η hη.le) (Probability.pure initial) initial
    hi (squareBudget η)
    (energy_budget variance η hη.le (Probability.pure initial))
    (Filter.Eventually.of_forall (historyRate_nonsummable η hη))
  simpa only [model_gradient] using h

end GaussianOptimization
end Stochastic.Optimization
