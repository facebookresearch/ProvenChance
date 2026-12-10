-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Integrability

@[expose] public section

namespace Stochastic.Optimization

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

namespace GradientKernel

noncomputable def energy (model : GradientKernel E) (rate : LearningRate E)
    (initial : Probability E) (n : Nat) : ℝ :=
  ∫ h, (rate.value n h)^2 ∂model.historyLaw rate initial n

theorem initial_expectation (model : GradientKernel E) (rate : LearningRate E)
    (initial : Probability E) (f : E → ℝ) (hf : Measurable f) :
    (∫ path, f (path 0) ∂(model.trajectory rate initial).law) = ∫ x, f x ∂initial.measure := by
  have h := integral_map (φ := fun path : Nat → E => path 0) (f := f)
    (μ := (model.trajectory rate initial).law) (measurable_pi_apply 0).aemeasurable
    hf.stronglyMeasurable.aestronglyMeasurable
  rw [Trajectory.initial_law] at h
  exact h.symm

/-- Integrate a conditional one-step drift. Rewards can depend on the whole
history and therefore stay inside the expectation. -/
theorem drift (model : GradientKernel E) (rate : LearningRate E) (initial : Probability E)
    (n : Nat) (f : E → ℝ) (hf : Measurable f)
    (hic : Integrable (fun path => f (path n)) (model.trajectory rate initial).law)
    (hin : Integrable (fun path => f (path (n+1))) (model.trajectory rate initial).law)
    (reward penalty : History E n → ℝ)
    (hir : Integrable reward (model.historyLaw rate initial n))
    (hip : Integrable penalty (model.historyLaw rate initial n))
    (hstep : ∀ h, (∫ g, f (current n h-rate.value n h • g) ∂(model.oracle n).kernel h) ≤
      f (current n h)-reward h+penalty h) :
    (∫ path, f (path (n+1)) ∂(model.trajectory rate initial).law) ≤
      (∫ path, f (path n) ∂(model.trajectory rate initial).law) -
        (∫ h, reward h ∂model.historyLaw rate initial n) +
          ∫ h, penalty h ∂model.historyLaw rate initial n := by
  let t := model.trajectory rate initial
  have hif := model.current_integrable rate initial n f hf hic
  have his : Integrable (fun h => ∫ x, f x ∂(t.step n).kernel h)
      (model.historyLaw rate initial n) :=
    integrable_history_integral (t.step_integrable n f hf hin)
  have hiupper : Integrable (fun h => f (current n h)-reward h+penalty h)
      (model.historyLaw rate initial n) := (hif.sub hir).add hip
  have hbound (h : History E n) : (∫ x, f x ∂(t.step n).kernel h) ≤
      f (current n h)-reward h+penalty h := by
    change (∫ x, f x ∂(model.stateStep rate n).kernel h) ≤ _
    rw [model.stateStep_apply, integral_map
      (φ := fun g => current n h-rate.value n h • g) (f := f)
      (measurable_const.sub (measurable_const.smul measurable_id)).aemeasurable
      hf.stronglyMeasurable.aestronglyMeasurable]
    exact hstep h
  rw [t.step_expectation n f hf hin]
  apply (integral_mono his hiupper hbound).trans_eq
  rw [integral_add (f := fun h => f (current n h)-reward h) (g := penalty) (hif.sub hir) hip,
    integral_sub (f := fun h => f (current n h)) (g := reward) hif hir,
    model.current_expectation rate initial n f hf]

end GradientKernel

namespace ConvexKernel

noncomputable def weightedRisk (model : ConvexKernel E) (rate : LearningRate E)
    (initial : Probability E) (u : E) (n : Nat) : ℝ :=
  ∫ h, rate.value n h*(model.objective (current n h)-model.objective u)
    ∂model.historyLaw rate initial n

noncomputable def distance (model : ConvexKernel E) (rate : LearningRate E)
    (initial : Probability E) (u : E) (n : Nat) : ℝ :=
  ∫ path, ‖path n-u‖^2 ∂(model.trajectory rate initial).law

variable [CompleteSpace E]

theorem distance_step (model : ConvexKernel E) (rate : LearningRate E) (initial : Probability E)
    (u : E) (n : Nat)
    (hd : ∀ k, Integrable (fun path => ‖path k-u‖^2) (model.trajectory rate initial).law)
    (hr : Integrable (fun h => rate.value n h*(model.objective (current n h)-model.objective u))
      (model.historyLaw rate initial n))
    (he : Integrable (fun h => (rate.value n h)^2) (model.historyLaw rate initial n)) :
    model.distance rate initial u (n+1) ≤ model.distance rate initial u n -
      2*model.weightedRisk rate initial u n + model.moment*model.energy rate initial n := by
  have h := model.drift rate initial n (fun x => ‖x-u‖^2)
    ((measurable_id.sub_const u).norm.pow_const 2) (hd n) (hd (n+1))
    (fun h => 2*(rate.value n h*(model.objective (current n h)-model.objective u)))
    (fun h => model.moment*(rate.value n h)^2) (hr.const_mul 2) (he.const_mul model.moment)
    (fun h => by
      convert model.one_step n h u (rate.value n h) (rate.nonneg n h) using 1
      ring)
  simpa only [distance, weightedRisk, GradientKernel.energy, integral_const_mul] using h

/-- Adaptive convex regret. The random learning rates remain inside both
weighted risk and energy; replacing them by their means is not valid. -/
theorem weighted_regret (model : ConvexKernel E) (rate : LearningRate E) (initial : Probability E)
    (u : E)
    (hd : ∀ k, Integrable (fun path => ‖path k-u‖^2) (model.trajectory rate initial).law)
    (hr : ∀ n, Integrable
      (fun h => rate.value n h*(model.objective (current n h)-model.objective u))
      (model.historyLaw rate initial n))
    (he : ∀ n, Integrable (fun h => (rate.value n h)^2) (model.historyLaw rate initial n))
    (N : Nat) :
    (∑ n ∈ Finset.range N, 2*model.weightedRisk rate initial u n) ≤
      (∫ x, ‖x-u‖^2 ∂initial.measure) + model.moment*∑ n ∈ Finset.range N,
        model.energy rate initial n := by
  have htel : ∀ N, (∑ n ∈ Finset.range N, 2*model.weightedRisk rate initial u n) ≤
      model.distance rate initial u 0 - model.distance rate initial u N +
        model.moment*∑ n ∈ Finset.range N, model.energy rate initial n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hs := model.distance_step rate initial u N hd (hr N) (he N)
      nlinarith
  have h0 : model.distance rate initial u 0 = ∫ x, ‖x-u‖^2 ∂initial.measure :=
    model.initial_expectation rate initial _ ((measurable_id.sub_const u).norm.pow_const 2)
  have hn : 0 ≤ model.distance rate initial u N := integral_nonneg (fun _ => sq_nonneg _)
  rw [h0] at htel
  linarith [htel N]

end ConvexKernel

namespace SmoothKernel

noncomputable def value (model : SmoothKernel E) (rate : LearningRate E)
    (initial : Probability E) (n : Nat) : ℝ :=
  ∫ path, model.objective (path n) ∂(model.trajectory rate initial).law

noncomputable def weightedStationarity (model : SmoothKernel E) (rate : LearningRate E)
    (initial : Probability E) (n : Nat) : ℝ :=
  ∫ h, rate.value n h*‖model.gradient (current n h)‖^2 ∂model.historyLaw rate initial n

variable [CompleteSpace E]

theorem value_step (model : SmoothKernel E) (rate : LearningRate E) (initial : Probability E)
    (n : Nat)
    (hf : ∀ k, Integrable (fun path => model.objective (path k)) (model.trajectory rate initial).law)
    (hg : Integrable (fun h => rate.value n h*‖model.gradient (current n h)‖^2)
      (model.historyLaw rate initial n))
    (he : Integrable (fun h => (rate.value n h)^2) (model.historyLaw rate initial n)) :
    model.value rate initial (n+1) ≤ model.value rate initial n -
      model.weightedStationarity rate initial n + model.lipschitz/2*model.moment*
        model.energy rate initial n := by
  have h := model.drift rate initial n model.objective model.objective_continuous.measurable
    (hf n) (hf (n+1)) (fun h => rate.value n h*‖model.gradient (current n h)‖^2)
    (fun h => model.lipschitz/2*model.moment*(rate.value n h)^2) hg
    (he.const_mul (model.lipschitz/2*model.moment))
    (fun h => by
      convert model.one_step n h (rate.value n h) using 1
      ring)
  simpa only [value, weightedStationarity, GradientKernel.energy, integral_const_mul] using h

/-- The smooth bound is valid for the genuine derivative and a continuous
oracle, with arbitrary admissible history-dependent learning rates. -/
theorem weighted_stationarity (model : SmoothKernel E) (rate : LearningRate E)
    (initial : Probability E)
    (hf : ∀ k, Integrable (fun path => model.objective (path k)) (model.trajectory rate initial).law)
    (hg : ∀ n, Integrable (fun h => rate.value n h*‖model.gradient (current n h)‖^2)
      (model.historyLaw rate initial n))
    (he : ∀ n, Integrable (fun h => (rate.value n h)^2) (model.historyLaw rate initial n))
    (N : Nat) :
    (∑ n ∈ Finset.range N, model.weightedStationarity rate initial n) ≤
      (∫ x, model.objective x ∂initial.measure) - model.lower +
        model.lipschitz/2*model.moment*∑ n ∈ Finset.range N, model.energy rate initial n := by
  have htel : ∀ N, (∑ n ∈ Finset.range N, model.weightedStationarity rate initial n) ≤
      model.value rate initial 0 - model.value rate initial N +
        model.lipschitz/2*model.moment*∑ n ∈ Finset.range N, model.energy rate initial n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hs := model.value_step rate initial N hf (hg N) (he N)
      nlinarith
  have h0 : model.value rate initial 0 = ∫ x, model.objective x ∂initial.measure :=
    model.initial_expectation rate initial _ model.objective_continuous.measurable
  have hb : model.lower ≤ model.value rate initial N := by
    have h := integral_mono (integrable_const model.lower) (hf N)
      (fun path => model.bounded_below (path N))
    simpa only [value, integral_const, probReal_univ, one_smul] using h
  rw [h0] at htel
  linarith [htel N]

end SmoothKernel
end Stochastic.Optimization
