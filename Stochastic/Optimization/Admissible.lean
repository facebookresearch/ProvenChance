-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Adaptive

@[expose] public section

namespace Stochastic.Optimization

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

namespace ConvexKernel

omit [BorelSpace E] [SecondCountableTopology E] in
theorem risk_abs_le (model : ConvexKernel E) (x u : E) :
    |model.objective x-model.objective u| ≤ (model.moment+1)*‖x-u‖ := by
  have hx := (model.subgradient x u).trans
    ((real_inner_le_norm (model.gradient x) (x-u)).trans
      (mul_le_mul_of_nonneg_right (model.gradient_norm_le x) (norm_nonneg _)))
  have hu := (model.subgradient u x).trans
    ((real_inner_le_norm (model.gradient u) (u-x)).trans
      (mul_le_mul_of_nonneg_right (model.gradient_norm_le u) (norm_nonneg _)))
  rw [norm_sub_rev] at hu
  exact abs_le.mpr ⟨by linarith, hx⟩

theorem risk_integrable (model : ConvexKernel E) (rate : LearningRate E)
    (initial : Probability E) (u : E) (n : Nat)
    (hd : Integrable (fun path => ‖path n-u‖^2) (model.trajectory rate initial).law) :
    Integrable (fun h => model.objective (current n h)-model.objective u)
      (model.historyLaw rate initial n) := by
  have hdc := model.current_integrable rate initial n (fun x => ‖x-u‖^2)
    ((measurable_id.sub_const u).norm.pow_const 2) hd
  have hm : Measurable (fun h : History E n => current n h-u) :=
    (measurable_pi_apply (X := fun _ : Finset.Iic n => E) ⟨n, by simp⟩).sub_const u
  have hlp : MemLp (fun h : History E n => current n h-u) 2
      (model.historyLaw rate initial n) :=
    (memLp_two_iff_integrable_sq_norm (f := fun h : History E n => current n h-u)
      (μ := model.historyLaw rate initial n)
      hm.stronglyMeasurable.aestronglyMeasurable).mpr hdc
  have hn := hlp.norm.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  apply (hn.const_mul (model.moment+1)).mono'
    ((model.objective_measurable.comp (measurable_pi_apply _)).sub_const _).stronglyMeasurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun h => by
    rw [Real.norm_eq_abs]
    exact model.risk_abs_le (current n h) u)

theorem weightedRisk_integrable (model : ConvexKernel E) (rate : LearningRate E)
    (hb : rate.Bounded) (initial : Probability E) (u : E) (n : Nat)
    (hd : Integrable (fun path => ‖path n-u‖^2) (model.trajectory rate initial).law) :
    Integrable (fun h => rate.value n h*(model.objective (current n h)-model.objective u))
      (model.historyLaw rate initial n) := by
  obtain ⟨A, _, hA⟩ := hb n
  apply (model.risk_integrable rate initial u n hd).bdd_mul
    (rate.measurable n).stronglyMeasurable.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro h
  simpa only [Real.norm_eq_abs, abs_of_nonneg (rate.nonneg n h)] using hA h

/-- Finite initial variance and bounded adapted rates automatically discharge
every integrability condition in the continuous convex regret bound. -/
theorem weighted_regret_bounded (model : ConvexKernel E) (rate : LearningRate E)
    (hb : rate.Bounded) (initial : Probability E) (u : E)
    (hi : Integrable (fun x => ‖x-u‖^2) initial.measure) (N : Nat) :
    (∑ n ∈ Finset.range N, 2*model.weightedRisk rate initial u n) ≤
      (∫ x, ‖x-u‖^2 ∂initial.measure) + model.moment*∑ n ∈ Finset.range N,
        model.energy rate initial n := by
  have hd := model.trajectory_square_integrable rate hb initial u hi
  exact model.weighted_regret rate initial u hd
    (fun n => model.weightedRisk_integrable rate hb initial u n (hd n))
    (fun n => rate.square_integrable hb n _) N

end ConvexKernel

namespace SmoothKernel

omit [CompleteSpace E] in
theorem objective_integrable (model : SmoothKernel E) (rate : LearningRate E)
    (initial : Probability E) (u : E) (n : Nat)
    (hd : Integrable (fun path => ‖path n-u‖^2) (model.trajectory rate initial).law) :
    Integrable (fun path => model.objective (path n)) (model.trajectory rate initial).law := by
  have hm : Measurable (fun path : Nat → E => path n-u) :=
    (measurable_pi_apply (X := fun _ : Nat => E) n).sub_const u
  have hlp : MemLp (fun path : Nat → E => path n-u) 2 (model.trajectory rate initial).law :=
    (memLp_two_iff_integrable_sq_norm (f := fun path : Nat → E => path n-u)
      (μ := (model.trajectory rate initial).law)
      hm.stronglyMeasurable.aestronglyMeasurable).mpr hd
  have hstate := hlp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hinner : Integrable (fun path => inner ℝ (model.gradient u) (path n-u))
      (model.trajectory rate initial).law := by
    simpa only [innerSL_apply_apply] using (innerSL ℝ (model.gradient u)).integrable_comp hstate
  exact integrable_of_le_of_le
    (model.objective_continuous.measurable.comp (measurable_pi_apply n)).stronglyMeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun path => model.bounded_below (path n)))
    (Filter.Eventually.of_forall (fun path => model.smooth u (path n)))
    (integrable_const _) (((integrable_const _).add hinner).add (hd.const_mul (model.lipschitz/2)))

theorem stationarity_integrable (model : SmoothKernel E) (rate : LearningRate E)
    (initial : Probability E) (n : Nat) :
    Integrable (fun h => ‖model.gradient (current n h)‖^2) (model.historyLaw rate initial n) := by
  apply bounded_integrable
    ((model.gradient_measurable.comp (measurable_pi_apply _)).norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable
    model.moment
  intro h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact model.gradient_sq_le _

theorem weightedStationarity_integrable (model : SmoothKernel E) (rate : LearningRate E)
    (hb : rate.Bounded) (initial : Probability E) (n : Nat) :
    Integrable (fun h => rate.value n h*‖model.gradient (current n h)‖^2)
      (model.historyLaw rate initial n) := by
  obtain ⟨A, _, hA⟩ := hb n
  apply (model.stationarity_integrable rate initial n).bdd_mul
    (rate.measurable n).stronglyMeasurable.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro h
  simpa only [Real.norm_eq_abs, abs_of_nonneg (rate.nonneg n h)] using hA h

/-- The continuous smooth bound has no remaining routine integrability
hypotheses for a finite-variance initial law and bounded adapted rates. -/
theorem weighted_stationarity_bounded (model : SmoothKernel E) (rate : LearningRate E)
    (hb : rate.Bounded) (initial : Probability E) (u : E)
    (hi : Integrable (fun x => ‖x-u‖^2) initial.measure) (N : Nat) :
    (∑ n ∈ Finset.range N, model.weightedStationarity rate initial n) ≤
      (∫ x, model.objective x ∂initial.measure) - model.lower +
        model.lipschitz/2*model.moment*∑ n ∈ Finset.range N, model.energy rate initial n := by
  have hd := model.trajectory_square_integrable rate hb initial u hi
  exact model.weighted_stationarity rate initial
    (fun n => model.objective_integrable rate initial u n (hd n))
    (model.weightedStationarity_integrable rate hb initial)
    (fun n => rate.square_integrable hb n _) N

end SmoothKernel
end Stochastic.Optimization
