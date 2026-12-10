-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.KernelTrajectory

@[expose] public section

namespace Stochastic.Optimization

open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem bounded_integrable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → ℝ} (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ a, ‖f a‖ ≤ C) :
    Integrable f μ := ⟨hf, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hC)⟩

theorem distance_update_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x g u : E) (η : ℝ) :
    ‖(x - η • g) - u‖^2 ≤ 2*‖x-u‖^2 + 2*η^2*‖g‖^2 := by
  rw [show (x - η • g) - u = (x-u) - η • g by abel]
  have ht := norm_sub_le (x-u) (η • g)
  rw [norm_smul, Real.norm_eq_abs] at ht
  nlinarith [norm_nonneg ((x-u)-η • g), norm_nonneg (x-u), norm_nonneg g,
    abs_nonneg η, sq_abs η, sq_nonneg (‖x-u‖ - |η| * ‖g‖)]

namespace LearningRate

variable {E : Type*} [MeasurableSpace E]

/-- A separate finite bound at each time permits arbitrary measurable
history dependence and diminishing schedules. -/
def Bounded (rate : LearningRate E) : Prop :=
  ∀ n, ∃ A : ℝ, 0 ≤ A ∧ ∀ h, rate.value n h ≤ A

theorem square_integrable (rate : LearningRate E) (hb : rate.Bounded) (n : Nat)
    (μ : Measure (History E n)) [IsFiniteMeasure μ] :
    Integrable (fun h => (rate.value n h)^2) μ := by
  obtain ⟨A, hA, hbound⟩ := hb n
  apply bounded_integrable ((rate.measurable n).pow_const 2).stronglyMeasurable.aestronglyMeasurable
    (A^2)
  intro h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [rate.nonneg n h, hbound h]

end LearningRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

namespace GradientKernel

theorem distance_upper (model : GradientKernel E) (n : Nat) (h : History E n) (u : E) (η : ℝ) :
    (∫ g, ‖(current n h - η • g)-u‖^2 ∂(model.oracle n).kernel h) ≤
      2*‖current n h-u‖^2 + 2*η^2*model.moment := by
  have hm := integral_mono (model.distance_integrable n h u η)
    ((integrable_const (2*‖current n h-u‖^2)).add
      ((model.square_integrable n h).const_mul (2*η^2)))
    (fun g => distance_update_upper (current n h) g u η)
  simp only [Pi.add_apply, integral_add (integrable_const _)
    ((model.square_integrable n h).const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hm
  have hsecond := mul_le_mul_of_nonneg_left (model.second_moment n h)
    (by positivity : 0 ≤ 2*η^2)
  linarith

theorem gradient_sq_le [CompleteSpace E] (model : GradientKernel E) (x : E) :
    ‖model.gradient x‖^2 ≤ model.moment := by
  let h : History E 0 := fun _ => x
  have hd := model.distance_expectation 0 h (x-model.gradient x) 1
  have hx : current 0 h = x := rfl
  rw [hx, sub_sub_cancel, real_inner_self_eq_norm_sq] at hd
  have hn : 0 ≤ ∫ g, ‖(current 0 h - (1 : ℝ) • g)-(x-model.gradient x)‖^2
      ∂(model.oracle 0).kernel h := integral_nonneg (fun _ => sq_nonneg _)
  rw [hx] at hn
  have hm := model.second_moment 0 h
  nlinarith

theorem gradient_norm_le [CompleteSpace E] (model : GradientKernel E) (x : E) :
    ‖model.gradient x‖ ≤ model.moment+1 := by
  have h := model.gradient_sq_le x
  have hM := model.moment_nonneg
  nlinarith [sq_nonneg (‖model.gradient x‖-1)]

section Measurable

variable [BorelSpace E] [SecondCountableTopology E]

noncomputable def historyLaw (model : GradientKernel E) (rate : LearningRate E)
    (initial : Probability E) (n : Nat) : Measure (History E n) :=
  (model.trajectory rate initial).law.map (Trajectory.take n)

instance (model : GradientKernel E) (rate : LearningRate E) (initial : Probability E) (n : Nat) :
    IsProbabilityMeasure (model.historyLaw rate initial n) := by
  unfold historyLaw
  infer_instance

theorem current_integrable (model : GradientKernel E) (rate : LearningRate E)
    (initial : Probability E) (n : Nat) (f : E → ℝ) (hf : Measurable f)
    (hi : Integrable (fun path => f (path n)) (model.trajectory rate initial).law) :
    Integrable (fun h => f (current n h)) (model.historyLaw rate initial n) :=
  (integrable_map_measure (hf.comp (measurable_pi_apply _)).stronglyMeasurable.aestronglyMeasurable
    (Trajectory.measurable_prefix n).aemeasurable).mpr hi

theorem current_expectation (model : GradientKernel E) (rate : LearningRate E)
    (initial : Probability E) (n : Nat) (f : E → ℝ) (hf : Measurable f) :
    (∫ h, f (current n h) ∂model.historyLaw rate initial n) =
      ∫ path, f (path n) ∂(model.trajectory rate initial).law := by
  unfold historyLaw
  rw [integral_map (φ := Trajectory.take n) (f := fun h => f (current n h))
    (Trajectory.measurable_prefix n).aemeasurable
    (hf.comp (measurable_pi_apply _)).stronglyMeasurable.aestronglyMeasurable]
  rfl

/-- Finite second moments propagate at every finite horizon for bounded
history-dependent rates. This supplies the drift theorem's integrability
instead of treating it as an unchecked side condition. -/
theorem trajectory_square_integrable (model : GradientKernel E) (rate : LearningRate E)
    (hb : rate.Bounded) (initial : Probability E) (u : E)
    (hi : Integrable (fun x => ‖x-u‖^2) initial.measure) :
    ∀ n, Integrable (fun path => ‖path n-u‖^2) (model.trajectory rate initial).law := by
  let t := model.trajectory rate initial
  have hf : Measurable (fun x : E => ‖x-u‖^2) := (measurable_id.sub_const u).norm.pow_const 2
  intro n
  induction n with
  | zero =>
    have hmap : Integrable (fun x => ‖x-u‖^2) (t.law.map (fun path => path 0)) := by
      rw [t.initial_law]
      exact hi
    exact hmap.comp_measurable (measurable_pi_apply 0)
  | succ n ihn =>
    let μh := model.historyLaw rate initial n
    let κ := (model.stateStep rate n).kernel
    have hcurrent : Integrable (fun h => ‖current n h-u‖^2) μh :=
      model.current_integrable rate initial n _ hf ihn
    have hr : Integrable (fun h => (rate.value n h)^2) μh := rate.square_integrable hb n μh
    have hupper : Integrable (fun h => 2*‖current n h-u‖^2 +
        2*model.moment*(rate.value n h)^2) μh :=
      (hcurrent.const_mul 2).add (hr.const_mul (2*model.moment))
    have hcond (h : History E n) : Integrable (fun x => ‖x-u‖^2) (κ h) := by
      dsimp [κ]
      rw [model.stateStep_apply]
      exact (integrable_map_measure hf.stronglyMeasurable.aestronglyMeasurable
        (measurable_const.sub (measurable_const.smul measurable_id)).aemeasurable).mpr
          (model.distance_integrable n h u (rate.value n h))
    have hbound (h : History E n) : (∫ x, ‖x-u‖^2 ∂κ h) ≤
        2*‖current n h-u‖^2 + 2*model.moment*(rate.value n h)^2 := by
      dsimp [κ]
      rw [model.stateStep_apply, integral_map
        (φ := fun g => current n h - rate.value n h • g) (f := fun x => ‖x-u‖^2)
        (measurable_const.sub (measurable_const.smul measurable_id)).aemeasurable
        hf.stronglyMeasurable.aestronglyMeasurable]
      convert model.distance_upper n h u (rate.value n h) using 1
      ring
    have houter : Integrable (fun h => ∫ x, ‖x-u‖^2 ∂κ h) μh := by
      apply hupper.mono' (hf.stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro h
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
      exact hbound h
    have hprod : Integrable (fun hx : (History E n) × E => ‖hx.2-u‖^2) (μh ⊗ₘ κ) := by
      apply (Measure.integrable_compProd_iff (f := fun hx : (History E n) × E => ‖hx.2-u‖^2)
        (hf.comp measurable_snd).stronglyMeasurable.aestronglyMeasurable).mpr
      constructor
      · exact Filter.Eventually.of_forall hcond
      · simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact houter
    change Integrable (fun hx : (History E n) × E => ‖hx.2-u‖^2)
      (t.law.map (Trajectory.take n) ⊗ₘ (t.step n).kernel) at hprod
    rw [t.step_joint_law] at hprod
    exact hprod.comp_measurable ((Trajectory.measurable_prefix n).prodMk (measurable_pi_apply (n+1)))

end Measurable

end GradientKernel
end Stochastic.Optimization
