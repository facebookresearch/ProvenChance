-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Smooth
public import Stochastic.Trajectory
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

namespace Stochastic.Optimization

open MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev History (E : Type*) (n : Nat) := (Finset.Iic n) → E

def current {E : Type*} (n : Nat) (h : History E n) : E := h ⟨n, by simp⟩

structure LearningRate (E : Type*) [MeasurableSpace E] where
  value : (n : Nat) → History E n → ℝ
  measurable : ∀ n, Measurable (value n)
  nonneg : ∀ n h, 0 ≤ value n h

namespace LearningRate

variable {E : Type*} [MeasurableSpace E]

def deterministic (rate : Nat → ℝ) (hr : ∀ n, 0 ≤ rate n) : LearningRate E :=
  ⟨fun n _ => rate n, fun _ => measurable_const, fun n _ => hr n⟩

end LearningRate

/-- A normalized continuous gradient oracle may inspect the entire observed
history. Mean and second moment belong to this actual kernel. -/
structure GradientKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] where
  gradient : E → E
  gradient_measurable : Measurable gradient
  oracle : (n : Nat) → Transition (History E n) E
  moment : ℝ
  moment_nonneg : 0 ≤ moment
  integrable : ∀ n h, Integrable id ((oracle n).kernel h)
  square_integrable : ∀ n h, Integrable (fun g => ‖g‖^2) ((oracle n).kernel h)
  unbiased : ∀ n h, (∫ g, g ∂(oracle n).kernel h) = gradient (current n h)
  second_moment : ∀ n h, (∫ g, ‖g‖^2 ∂(oracle n).kernel h) ≤ moment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

namespace GradientKernel

theorem inner_integrable (model : GradientKernel E) (n : Nat) (h : History E n) (u : E) :
    Integrable (fun g => inner ℝ g u) ((model.oracle n).kernel h) := by
  simpa only [innerSL_apply_apply, id_eq, real_inner_comm] using
    (innerSL ℝ u).integrable_comp (model.integrable n h)

theorem inner_expectation [CompleteSpace E] (model : GradientKernel E)
    (n : Nat) (h : History E n) (u : E) :
    (∫ g, inner ℝ g u ∂(model.oracle n).kernel h) = inner ℝ (model.gradient (current n h)) u := by
  have hi := (innerSL ℝ u).integral_comp_comm (model.integrable n h)
  simpa only [id_eq, innerSL_apply_apply, real_inner_comm, model.unbiased n h] using hi

theorem distance_integrable (model : GradientKernel E) (n : Nat) (h : History E n)
    (u : E) (η : ℝ) :
    Integrable (fun g => ‖(current n h - η • g) - u‖^2) ((model.oracle n).kernel h) := by
  simp_rw [distance_update]
  exact ((integrable_const _).sub ((model.inner_integrable n h (current n h-u)).const_mul _)).add
    ((model.square_integrable n h).const_mul _)

theorem distance_expectation [CompleteSpace E] (model : GradientKernel E) (n : Nat) (h : History E n)
    (u : E) (η : ℝ) :
    (∫ g, ‖(current n h - η • g) - u‖^2 ∂(model.oracle n).kernel h) =
      ‖current n h-u‖^2 - 2*η*inner ℝ (model.gradient (current n h)) (current n h-u) +
        η^2*(∫ g, ‖g‖^2 ∂(model.oracle n).kernel h) := by
  simp_rw [distance_update]
  rw [integral_add (f := fun g => ‖current n h-u‖^2 - 2*η*inner ℝ g (current n h-u))
      (g := fun g => η^2*‖g‖^2) ((integrable_const _).sub
      ((model.inner_integrable n h (current n h-u)).const_mul _))
      ((model.square_integrable n h).const_mul _),
    integral_sub (f := fun _ => ‖current n h-u‖^2)
      (g := fun g => 2*η*inner ℝ g (current n h-u))
      (integrable_const _) ((model.inner_integrable n h (current n h-u)).const_mul _),
    integral_const_mul, integral_const_mul, model.inner_expectation]
  simp

section Measurable

variable [BorelSpace E] [SecondCountableTopology E]

noncomputable def stateStep (model : GradientKernel E) (rate : LearningRate E) (n : Nat) :
    Transition (History E n) E :=
  Transition.ofFamily
    (fun h => ((model.oracle n).law h).map (fun g => current n h - rate.value n h • g)
      (measurable_const.sub (measurable_const.smul measurable_id)))
    (Probability.measurable_map_param _ _ (fun _ =>
      measurable_const.sub (measurable_const.smul measurable_id))
      (model.oracle n).kernel.measurable
      (((measurable_pi_apply _).comp measurable_fst).sub
        ((rate.measurable n).comp measurable_fst |>.smul measurable_snd)))

theorem stateStep_apply (model : GradientKernel E) (rate : LearningRate E)
    (n : Nat) (h : History E n) :
    (model.stateStep rate n).kernel h = ((model.oracle n).kernel h).map
      (fun g => current n h - rate.value n h • g) := rfl

noncomputable def trajectory (model : GradientKernel E) (rate : LearningRate E)
    (initial : Probability E) : Trajectory E :=
  ⟨initial, model.stateStep rate⟩

end Measurable

/-- Finite oracles embed with the identical laws and moments. Measurability
of the family is required when states form a continuous space. -/
noncomputable def ofProgram [MeasurableSingletonClass E] [CompleteSpace E]
    (gradient : E → E) (hg : Measurable gradient)
    (oracle : (n : Nat) → History E n → Program E)
    (ho : ∀ n, Measurable (fun h => (oracle n h).law.toMeasure))
    (M : ℝ) (hM : 0 ≤ M)
    (hunbiased : ∀ n h, (oracle n h).expect id = gradient (current n h))
    (hmoment : ∀ n h, (oracle n h).expect (fun g => ‖g‖^2) ≤ M) : GradientKernel E where
  gradient := gradient
  gradient_measurable := hg
  oracle n := Transition.ofFamily (fun h => Probability.ofProgram (oracle n h)) (ho n)
  moment := M
  moment_nonneg := hM
  integrable n h := Program.integrable_law (oracle n h) id
  square_integrable n h := Program.integrable_law (oracle n h) (fun g => ‖g‖^2)
  unbiased n h := by
    change (∫ g, id g ∂(oracle n h).law.toMeasure) = _
    rw [← Program.expect_eq_integral]
    exact hunbiased n h
  second_moment n h := by
    change (∫ g, ‖g‖^2 ∂(oracle n h).law.toMeasure) ≤ _
    rw [← Program.expect_eq_integral]
    exact hmoment n h

end GradientKernel

structure ConvexKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] extends GradientKernel E where
  objective : E → ℝ
  objective_measurable : Measurable objective
  subgradient : ∀ x u, objective x - objective u ≤ inner ℝ (gradient x) (x-u)

namespace ConvexKernel

theorem one_step [CompleteSpace E] (model : ConvexKernel E) (n : Nat) (h : History E n) (u : E)
    (η : ℝ) (hη : 0 ≤ η) :
    (∫ g, ‖(current n h - η • g) - u‖^2 ∂(model.oracle n).kernel h) ≤
      ‖current n h-u‖^2 - 2*η*(model.objective (current n h)-model.objective u) +
        η^2*model.moment := by
  rw [model.distance_expectation]
  have hg := mul_le_mul_of_nonneg_left (model.subgradient (current n h) u)
    (show 0 ≤ 2*η by positivity)
  have hm := mul_le_mul_of_nonneg_left (model.second_moment n h) (sq_nonneg η)
  linarith

end ConvexKernel

structure SmoothKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] extends GradientKernel E where
  objective : E → ℝ
  gradient_correct : ∀ x, HasFDerivAt objective (innerSL ℝ (gradient x)) x
  lipschitz : ℝ
  lipschitz_nonneg : 0 ≤ lipschitz
  lower : ℝ
  bounded_below : ∀ x, lower ≤ objective x
  smooth : ∀ x y, objective y ≤ objective x + inner ℝ (gradient x) (y-x) +
    lipschitz/2 * ‖y-x‖^2

namespace SmoothKernel

theorem objective_continuous (model : SmoothKernel E) : Continuous model.objective :=
  continuous_iff_continuousAt.mpr (fun x => (model.gradient_correct x).continuousAt)

theorem update_upper (model : SmoothKernel E) (x g : E) (η : ℝ) :
    model.objective (x - η • g) ≤ model.objective x -
      η*inner ℝ g (model.gradient x) + model.lipschitz/2*η^2*‖g‖^2 := by
  have h := model.smooth x (x - η • g)
  have he : (x - η • g) - x = -η • g := by simp [sub_eq_add_neg, neg_smul]
  rw [he] at h
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at h
  rw [real_inner_comm] at h
  convert h using 1
  ring

variable [BorelSpace E] [SecondCountableTopology E]

theorem update_integrable (model : SmoothKernel E) (n : Nat) (h : History E n) (η : ℝ) :
    Integrable (fun g => model.objective (current n h - η • g)) ((model.oracle n).kernel h) :=
  integrable_of_le_of_le
    ((model.objective_continuous.measurable.comp
      (measurable_const.sub (measurable_const.smul measurable_id))).stronglyMeasurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun _ => model.bounded_below _))
    (Filter.Eventually.of_forall (fun g => model.update_upper (current n h) g η))
    (integrable_const _) (((integrable_const _).sub
      ((model.inner_integrable n h (model.gradient (current n h))).const_mul _)).add
      ((model.square_integrable n h).const_mul _))

theorem one_step [CompleteSpace E] (model : SmoothKernel E) (n : Nat) (h : History E n) (η : ℝ) :
    (∫ g, model.objective (current n h - η • g) ∂(model.oracle n).kernel h) ≤
      model.objective (current n h) - η*‖model.gradient (current n h)‖^2 +
        model.lipschitz/2*η^2*model.moment := by
  apply (integral_mono (model.update_integrable n h η)
    (((integrable_const _).sub ((model.inner_integrable n h
      (model.gradient (current n h))).const_mul _)).add
      ((model.square_integrable n h).const_mul _))
    (fun g => model.update_upper (current n h) g η)).trans
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [integral_add (f := fun g => model.objective (current n h) -
      η*inner ℝ g (model.gradient (current n h)))
      (g := fun g => model.lipschitz/2*η^2*‖g‖^2) ((integrable_const _).sub
      ((model.inner_integrable n h (model.gradient (current n h))).const_mul _))
      ((model.square_integrable n h).const_mul _),
    integral_sub (f := fun _ => model.objective (current n h))
      (g := fun g => η*inner ℝ g (model.gradient (current n h))) (integrable_const _)
      ((model.inner_integrable n h (model.gradient (current n h))).const_mul _),
    integral_const_mul, integral_const_mul, model.inner_expectation, real_inner_self_eq_norm_sq]
  simp only [integral_const, probReal_univ, one_smul]
  have hL := model.lipschitz_nonneg
  have hm := mul_le_mul_of_nonneg_left (model.second_moment n h)
    (by positivity : 0 ≤ model.lipschitz/2*η^2)
  linarith

end SmoothKernel

end Stochastic.Optimization
