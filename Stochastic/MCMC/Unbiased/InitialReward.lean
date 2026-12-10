-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.Trajectory
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory
open MeasureTheory
open scoped BigOperators

noncomputable def firstState {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) : Option (Fin N) :=
  Initialization.first (Initialization.trajectory plan 3 bits).1

def rewardValue {N : Nat} (reward : Fin N → ℚ) : Option (Fin N) → ℝ
  | none => 0
  | some a => reward a

noncomputable def initialReward {N : Nat} (plan : UnbiasedPlan N) : (Nat → Bool) → ℝ :=
  rewardValue (fun a : Fin N => plan.reward[a.val]) ∘ firstState plan

theorem measurable_firstState {N : Nat} (plan : UnbiasedPlan N) : Measurable (firstState plan) :=
  (measurable_of_countable Initialization.first).comp
    (measurable_fst.comp (Initialization.measurable_trajectory plan 3))

theorem firstState_law {N : Nat} (plan : UnbiasedPlan N) :
    FairBitStream.measure.map (firstState plan)=(plan.initial.pmf.map some).toMeasure := by
  have mh : Measurable (fun bits => (Initialization.trajectory plan 3 bits).1) :=
    measurable_fst.comp (Initialization.measurable_trajectory plan 3)
  change FairBitStream.measure.map (Initialization.first ∘ fun bits => (Initialization.trajectory plan 3 bits).1)=_
  rw [← Measure.map_map (measurable_of_countable Initialization.first) mh,Initialization.history_law,
    PMF.toMeasure_map _ _ (measurable_of_countable _),Initialization.first_pmf]

theorem initialReward_integrable {N : Nat} (plan : UnbiasedPlan N) :
    Integrable (initialReward plan) FairBitStream.measure := by
  let f := rewardValue (fun a : Fin N => plan.reward[a.val])
  have hf : Integrable f (FairBitStream.measure.map (firstState plan)) := by
    rw [firstState_law]
    exact Integrable.of_finite
  exact (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
    (measurable_firstState plan).aemeasurable).1 hf

/-- The initial reward uses the actual first DDG draw, whose law remains the
admitted exact initial distribution after adaptive initialization. -/
theorem initialReward_expectation {N : Nat} (plan : UnbiasedPlan N) :
    (∫ bits, initialReward plan bits ∂FairBitStream.measure)=
      (finiteExpectation plan.initial (fun a : Fin N => plan.reward[a.val]) : ℝ) := by
  let f := rewardValue (fun a : Fin N => plan.reward[a.val])
  change (∫ bits, f (firstState plan bits) ∂FairBitStream.measure)=_
  rw [← integral_map_of_stronglyMeasurable (measurable_firstState plan) (measurable_of_countable f).stronglyMeasurable,
    firstState_law,← PMF.toMeasure_map some _ (measurable_of_countable some),
    integral_map_of_stronglyMeasurable (measurable_of_countable some) (measurable_of_countable f).stronglyMeasurable,
    PMF.integral_eq_sum]
  unfold finiteExpectation
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Speculative.Mass.pmf_apply,ENNReal.toReal_ofReal (by exact_mod_cast plan.initial.nonnegative a),smul_eq_mul,Rat.cast_mul]
  rfl

end Stochastic.FiniteCoupling.LaggedTrajectory
