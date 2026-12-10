-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Optimization.Admissible
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

namespace Stochastic.Trajectory

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {E : Type*} [MeasurableSpace E]

/-- An independent uniform selector among the first `N` states, including
the initial state. This is a mixture of the actual trajectory marginals. -/
noncomputable def randomPrefix (t : Trajectory E) (N : Nat) (hN : 0 < N) : Probability E :=
  (Probability.ofProgram (Program.uniform N hN)).bind
    (fun i => Probability.ofMeasure (t.law.map (fun path => path i.val))) Measurable.of_discrete

theorem randomPrefix_measure (t : Trajectory E) (N : Nat) (hN : 0 < N) :
    (t.randomPrefix N hN).measure =
      ∑ i : Fin N, (N : ENNReal)⁻¹ • t.law.map (fun path => path i.val) := by
  ext s hs
  rw [randomPrefix, Probability.bind_measure,
    Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_fintype]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  simp only [Probability.ofProgram, Probability.ofMeasure, Program.law_uniform,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniformLaw_apply,
    smul_apply, smul_eq_mul, mul_comm]

theorem randomPrefix_expectation (t : Trajectory E) (N : Nat) (hN : 0 < N)
    (f : E → ℝ) (hf : Measurable f) (hi : ∀ n, Integrable (fun path => f (path n)) t.law) :
    (∫ x, f x ∂(t.randomPrefix N hN).measure) =
      (∑ n ∈ Finset.range N, ∫ path, f (path n) ∂t.law)/(N : ℝ) := by
  have him (i : Fin N) : Integrable f (t.law.map (fun path => path i.val)) :=
    (integrable_map_measure hf.stronglyMeasurable.aestronglyMeasurable
      (measurable_pi_apply i.val).aemeasurable).mpr (hi i.val)
  rw [randomPrefix_measure, integral_finsetSum_measure
    (fun i _ => (him i).smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN.ne')))]
  have hmap (i : Fin N) : (∫ x, f x ∂t.law.map (fun path => path i.val)) =
      ∫ path, f (path i.val) ∂t.law :=
    integral_map (φ := fun path : Nat → E => path i.val) (f := f)
      (measurable_pi_apply (X := fun _ : Nat => E) i.val).aemeasurable
      hf.stronglyMeasurable.aestronglyMeasurable
  simp only [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, hmap, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun n : Nat => ∫ path, f (path n) ∂t.law) N]
  exact (div_eq_inv_mul _ _).symm

end Stochastic.Trajectory

namespace Stochastic.Optimization

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

def constantRate (η : ℝ) (hη : 0 ≤ η) : LearningRate E :=
  LearningRate.deterministic (fun _ => η) (fun _ => hη)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] in
theorem constantRate_bounded (η : ℝ) (hη : 0 ≤ η) : (constantRate (E := E) η hη).Bounded :=
  fun _ => ⟨η, hη, fun _ => le_rfl⟩

omit [CompleteSpace E] in
theorem constant_energy (model : GradientKernel E) (η : ℝ) (hη : 0 ≤ η)
    (initial : Probability E) (n : Nat) : model.energy (constantRate η hη) initial n = η^2 := by
  simp only [GradientKernel.energy, constantRate, LearningRate.deterministic,
    integral_const, probReal_univ, one_smul]

namespace ConvexKernel

/-- The first-`N` uniform selector is applied to the actual continuous-oracle
trajectory. Its expected convex excess risk is bounded for every comparator,
with finite initial variance discharging the integrability assumptions. -/
theorem randomized_risk (model : ConvexKernel E) (η : ℝ) (hη : 0 < η)
    (initial : Probability E) (u : E) (hi : Integrable (fun x => ‖x-u‖^2) initial.measure)
    (N : Nat) (hN : 0 < N) :
    (∫ x, model.objective x-model.objective u
      ∂((model.trajectory (constantRate η hη.le) initial).randomPrefix N hN).measure) ≤
      (∫ x, ‖x-u‖^2 ∂initial.measure)/(2*(N : ℝ)*η) + model.moment*η/2 := by
  let rate : LearningRate E := constantRate η hη.le
  let t := model.trajectory rate initial
  have hd := model.trajectory_square_integrable rate (constantRate_bounded η hη.le) initial u hi
  have hg (n : Nat) : Integrable (fun path => model.objective (path n)-model.objective u) t.law :=
    (model.risk_integrable rate initial u n (hd n)).comp_measurable (Trajectory.measurable_prefix n)
  rw [Trajectory.randomPrefix_expectation _ _ _ _ (model.objective_measurable.sub_const _) hg]
  have hw (n : Nat) : model.weightedRisk rate initial u n =
      η*(∫ path, model.objective (path n)-model.objective u ∂t.law) := by
    unfold weightedRisk
    change (∫ h, η*(model.objective (current n h)-model.objective u)
      ∂model.historyLaw rate initial n) = _
    rw [integral_const_mul, model.current_expectation rate initial n _
      (model.objective_measurable.sub_const _)]
  have h := model.weighted_regret_bounded rate (constantRate_bounded η hη.le) initial u hi N
  have he (n : Nat) : model.energy rate initial n = η^2 :=
    constant_energy model.toGradientKernel η hη.le initial n
  simp only [hw, ← mul_assoc, ← Finset.mul_sum, he, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
  apply (mul_le_mul_iff_right₀ (show 0 < 2*η by positivity)).mp
  have he : (2*η)*(((∫ x, ‖x-u‖^2 ∂initial.measure)/(2*(N : ℝ)*η) +
      model.moment*η/2)*(N : ℝ)) =
      (∫ x, ‖x-u‖^2 ∂initial.measure) + model.moment*((N : ℝ)*η^2) := by
    field_simp [hη.ne', Nat.cast_ne_zero.mpr hN.ne']
  rw [he]
  simpa only [mul_assoc] using h

end ConvexKernel

namespace SmoothKernel

/-- Continuous-oracle randomized-iterate bound. The squared-gradient risk of
the actual selected state is controlled, with all integrability discharged. -/
theorem randomized_stationarity (model : SmoothKernel E) (η : ℝ) (hη : 0 < η)
    (initial : Probability E) (u : E) (hi : Integrable (fun x => ‖x-u‖^2) initial.measure)
    (N : Nat) (hN : 0 < N) :
    (∫ x, ‖model.gradient x‖^2
      ∂((model.trajectory (constantRate η hη.le) initial).randomPrefix N hN).measure) ≤
      ((∫ x, model.objective x ∂initial.measure)-model.lower)/((N : ℝ)*η) +
        model.lipschitz*model.moment*η/2 := by
  let rate : LearningRate E := constantRate η hη.le
  let t := model.trajectory rate initial
  have hg (n : Nat) : Integrable (fun path => ‖model.gradient (path n)‖^2) t.law := by
    apply bounded_integrable
      ((model.gradient_measurable.comp (measurable_pi_apply (X := fun _ : Nat => E) n)).norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable
      model.moment
    intro path
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact model.gradient_sq_le _
  rw [Trajectory.randomPrefix_expectation _ _ _ _ (model.gradient_measurable.norm.pow_const 2) hg]
  have hw (n : Nat) : model.weightedStationarity rate initial n =
      η*(∫ path, ‖model.gradient (path n)‖^2 ∂t.law) := by
    unfold weightedStationarity
    change (∫ h, η*‖model.gradient (current n h)‖^2 ∂model.historyLaw rate initial n) = _
    rw [integral_const_mul, model.current_expectation rate initial n _
      (model.gradient_measurable.norm.pow_const 2)]
  have h := model.weighted_stationarity_bounded rate (constantRate_bounded η hη.le) initial u hi N
  have he (n : Nat) : model.energy rate initial n = η^2 := constant_energy model.toGradientKernel η hη.le initial n
  simp only [hw, ← Finset.mul_sum, he, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
  apply (mul_le_mul_iff_right₀ hη).mp
  have he : η*((((∫ x, model.objective x ∂initial.measure)-model.lower)/((N : ℝ)*η) +
      model.lipschitz*model.moment*η/2)*(N : ℝ)) =
      ((∫ x, model.objective x ∂initial.measure)-model.lower) +
        model.lipschitz/2*model.moment*((N : ℝ)*η^2) := by
    field_simp [hη.ne', Nat.cast_ne_zero.mpr hN.ne']
  rw [he]
  exact h

end SmoothKernel
end Stochastic.Optimization
