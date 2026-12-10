-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Kernel

@[expose] public section

namespace Stochastic.Trajectory

open MeasureTheory ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- The trajectory's first coordinate has the declared initial distribution. -/
theorem initial_law (t : Trajectory E) : t.law.map (fun path => path 0) = t.initial.measure := by
  let κ (n : Nat) := (t.step n).kernel
  have hk : (Kernel.traj (X := fun _ : Nat => E) κ 0).map (fun path : Nat → E => path 0) =
      Kernel.deterministic (fun h : (Finset.Iic 0) → E => h ⟨0, by simp⟩)
        (measurable_pi_apply _) := by
    have hf : (fun path : Nat → E => path 0) =
        (fun h : (Finset.Iic 0) → E => h ⟨0, by simp⟩) ∘ take 0 := rfl
    rw [hf, Kernel.map_comp_right _ (measurable_prefix 0) (measurable_pi_apply _)]
    change (((Kernel.traj (X := fun _ : Nat => E) κ 0).map (Preorder.frestrictLe 0)).map
      (fun h : (Finset.Iic 0) → E => h ⟨0, by simp⟩)) = _
    rw [Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Kernel.id_map]
  change ((Kernel.traj (X := fun _ : Nat => E) κ 0) ∘ₘ
    (t.initial.measure.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)).symm)).map
      (fun path => path 0) = _
  rw [Measure.map_comp _ _ (measurable_pi_apply 0), hk,
    Measure.deterministic_comp_eq_map (measurable_pi_apply _),
    Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.measurable _)]
  have he : (fun x : E => ((MeasurableEquiv.piUnique
      (fun _ : Finset.Iic 0 => E)).symm x) ⟨0, by simp⟩) = id := by
    funext x
    rfl
  simp only [Function.comp_def]
  rw [he, Measure.map_id]

theorem step_integrable (t : Trajectory E) (n : Nat) (f : E → ℝ) (hf : Measurable f)
    (hi : Integrable (fun path => f (path (n+1))) t.law) :
    Integrable (fun hx : ((Finset.Iic n) → E) × E => f hx.2)
      (t.law.map (take n) ⊗ₘ (t.step n).kernel) := by
  rw [t.step_joint_law]
  exact (integrable_map_measure (hf.comp measurable_snd).stronglyMeasurable.aestronglyMeasurable
    ((measurable_prefix n).prodMk (measurable_pi_apply (n+1))).aemeasurable).mpr hi

/-- Expected next-state observables integrate against the actual transition
from the observed history. Integrability is checked on the trajectory. -/
theorem step_expectation (t : Trajectory E) (n : Nat) (f : E → ℝ) (hf : Measurable f)
    (hi : Integrable (fun path => f (path (n+1))) t.law) :
    (∫ path, f (path (n+1)) ∂t.law) =
      ∫ h, ∫ x, f x ∂(t.step n).kernel h ∂t.law.map (take n) := by
  calc
    _ = ∫ hx : ((Finset.Iic n) → E) × E, f hx.2
        ∂(t.law.map (take n) ⊗ₘ (t.step n).kernel) := by
      rw [t.step_joint_law,
        integral_map (φ := fun path : Nat → E => (take n path, path (n+1)))
          (f := fun hx : ((Finset.Iic n) → E) × E => f hx.2)
          ((measurable_prefix n).prodMk (measurable_pi_apply (n+1))).aemeasurable
          (hf.comp measurable_snd).stronglyMeasurable.aestronglyMeasurable]
    _ = _ := Measure.integral_compProd (t.step_integrable n f hf hi)

end Stochastic.Trajectory

namespace Stochastic.Optimization

open MeasureTheory ProbabilityTheory

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} [SFinite μ] {κ : Kernel A B} [IsSFiniteKernel κ]

/-- The measure/kernel version of the integrability part of Fubini. -/
theorem integrable_history_integral {f : A × B → ℝ} (hf : Integrable f (μ ⊗ₘ κ)) :
    Integrable (fun a => ∫ b, f (a,b) ∂κ a) μ := by
  change Integrable f ((Kernel.const Unit μ ⊗ₖ Kernel.prodMkLeft Unit κ) ()) at hf
  simpa only [Kernel.const_apply, Kernel.prodMkLeft_apply] using hf.integral_compProd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

namespace GradientKernel

theorem step_expectation (model : GradientKernel E) (rate : LearningRate E)
    (initial : Probability E) (n : Nat) (f : E → ℝ) (hf : Measurable f)
    (hi : Integrable (fun path => f (path (n+1))) (model.trajectory rate initial).law) :
    (∫ path, f (path (n+1)) ∂(model.trajectory rate initial).law) =
      ∫ h, ∫ g, f (current n h - rate.value n h • g) ∂(model.oracle n).kernel h
        ∂(model.trajectory rate initial).law.map (Trajectory.take n) := by
  rw [Trajectory.step_expectation _ n f hf hi]
  congr 1
  funext h
  change (∫ x, f x ∂(model.stateStep rate n).kernel h) = _
  rw [stateStep_apply, integral_map (φ := fun g => current n h - rate.value n h • g) (f := f)
    (measurable_const.sub (measurable_const.smul measurable_id)).aemeasurable
    hf.stronglyMeasurable.aestronglyMeasurable]

end GradientKernel
end Stochastic.Optimization
