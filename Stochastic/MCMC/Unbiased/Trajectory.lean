-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.Initialization
public import Stochastic.MCMC.PathCoupling.BitStream
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory
open MeasureTheory ProbabilityTheory

noncomputable def initialState {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) : Option (Fin N × Fin N) :=
  Initialization.pair (Initialization.trajectory plan 3 bits).1

noncomputable def initialSource {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) : Nat → Bool :=
  (Initialization.trajectory plan 3 bits).2

noncomputable def trajectory {N : Nat} (plan : UnbiasedPlan N) :
    Nat → (Nat → Bool) → Option (Fin N × Fin N) × (Nat → Bool) :=
  AdaptiveMarkovStream.trajectory (initialState plan) (initialSource plan)
    (BitStream.output plan.stationary.chain) (BitStream.suffix plan.stationary.chain)

theorem measurable_initialState {N : Nat} (plan : UnbiasedPlan N) : Measurable (initialState plan) :=
  (measurable_of_countable Initialization.pair).comp
    (measurable_fst.comp (Initialization.measurable_trajectory plan 3))

theorem measurable_initialSource {N : Nat} (plan : UnbiasedPlan N) : Measurable (initialSource plan) :=
  measurable_snd.comp (Initialization.measurable_trajectory plan 3)

theorem initial_law {N : Nat} (plan : UnbiasedPlan N) :
    FairBitStream.measure.map (initialState plan)=
      ((productJoint (push plan.initial plan.stationary.chain.rows) plan.initial).pmf.map some).toMeasure := by
  have mh : Measurable (fun bits => (Initialization.trajectory plan 3 bits).1) :=
    measurable_fst.comp (Initialization.measurable_trajectory plan 3)
  change FairBitStream.measure.map (Initialization.pair ∘ fun bits => (Initialization.trajectory plan 3 bits).1)=_
  rw [← Measure.map_map (measurable_of_countable Initialization.pair) mh,
    Initialization.history_law,PMF.toMeasure_map _ _ (measurable_of_countable _),Initialization.pair_pmf]

theorem fresh {N : Nat} (plan : UnbiasedPlan N) :
    FairBitStream.measure.map (initialSource plan)=FairBitStream.measure ∧
      IndepFun (initialState plan) (initialSource plan) FairBitStream.measure :=
  ⟨(Initialization.fresh plan).1,
    (Initialization.fresh plan).2.comp (measurable_of_countable Initialization.pair) measurable_id⟩

theorem measurable_trajectory {N : Nat} (plan : UnbiasedPlan N) (n : Nat) : Measurable (trajectory plan n) :=
  AdaptiveMarkovStream.measurable_trajectory (initialState plan) (initialSource plan)
    (BitStream.output plan.stationary.chain) (BitStream.suffix plan.stationary.chain)
    (measurable_initialState plan) (measurable_initialSource plan)
    (BitStream.measurable_output plan.stationary.chain) (BitStream.measurable_suffix plan.stationary.chain) n

/-- Full finite-time laws of the actual adaptive cached-DDG pair trajectory. -/
theorem state_law {N : Nat} (plan : UnbiasedPlan N) (n : Nat) :
    FairBitStream.measure.map (fun bits => (trajectory plan n bits).1)=
      ((laggedJoint plan.stationary.chain plan.initial n).pmf.map some).toMeasure :=
  BitStream.trajectory_law plan.stationary.chain _ (initialState plan) (initialSource plan)
    (measurable_initialState plan) (measurable_initialSource plan) (fresh plan).1 (fresh plan).2 (initial_law plan) n

/-- Null divergence contributes zero to this real observable; the executable
estimator still retains divergence as `none` and never substitutes a reward. -/
def difference {N : Nat} (reward : Fin N → ℚ) : Option (Fin N × Fin N) → ℝ
  | none => 0
  | some pair => (reward pair.1-reward pair.2 : ℚ)

noncomputable def correction {N : Nat} (plan : UnbiasedPlan N) (n : Nat) (bits : Nat → Bool) : ℝ :=
  difference (fun a : Fin N => plan.reward[a.val]) (trajectory plan n bits).1

theorem measurable_correction {N : Nat} (plan : UnbiasedPlan N) (n : Nat) : Measurable (correction plan n) :=
  (measurable_of_countable (difference (fun a : Fin N => plan.reward[a.val]))).comp
    (measurable_fst.comp (measurable_trajectory plan n))

theorem integrable_correction {N : Nat} (plan : UnbiasedPlan N) (n : Nat) :
    Integrable (correction plan n) FairBitStream.measure := by
  let f := difference (fun a : Fin N => plan.reward[a.val])
  have hf : Integrable f (FairBitStream.measure.map (fun bits => (trajectory plan n bits).1)) := by
    rw [state_law]
    exact Integrable.of_finite
  exact (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
    (measurable_fst.comp (measurable_trajectory plan n)).aemeasurable).1 hf

theorem correction_expectation {N : Nat} (plan : UnbiasedPlan N) (n : Nat) :
    (∫ bits, correction plan n bits ∂FairBitStream.measure)=
      ((laggedJoint plan.stationary.chain plan.initial n).expectedDifference (fun a : Fin N => plan.reward[a.val]) : ℝ) := by
  let f := difference (fun a : Fin N => plan.reward[a.val])
  have ms : Measurable (fun bits => (trajectory plan n bits).1) :=
    measurable_fst.comp (measurable_trajectory plan n)
  change (∫ bits, f (trajectory plan n bits).1 ∂FairBitStream.measure)=_
  rw [← integral_map_of_stronglyMeasurable ms
    (measurable_of_countable f).stronglyMeasurable,state_law,
    ← PMF.toMeasure_map some _ (measurable_of_countable some),
    integral_map_of_stronglyMeasurable (measurable_of_countable some) (measurable_of_countable f).stronglyMeasurable]
  simpa only [f,difference] using Joint.integral_difference
    (laggedJoint plan.stationary.chain plan.initial n) (fun a : Fin N => plan.reward[a.val])

theorem correction_absolute_expectation {N : Nat} (plan : UnbiasedPlan N) (n : Nat) :
    (∫ bits, ‖correction plan n bits‖ ∂FairBitStream.measure)=
      ((laggedJoint plan.stationary.chain plan.initial n).expectedAbsolute (fun a : Fin N => plan.reward[a.val]) : ℝ) := by
  let f : Option (Fin N × Fin N) → ℝ := fun value => ‖difference (fun a : Fin N => plan.reward[a.val]) value‖
  have ms : Measurable (fun bits => (trajectory plan n bits).1) :=
    measurable_fst.comp (measurable_trajectory plan n)
  change (∫ bits, f (trajectory plan n bits).1 ∂FairBitStream.measure)=_
  rw [← integral_map_of_stronglyMeasurable ms
    (measurable_of_countable f).stronglyMeasurable,state_law,
    ← PMF.toMeasure_map some _ (measurable_of_countable some),
    integral_map_of_stronglyMeasurable (measurable_of_countable some) (measurable_of_countable f).stronglyMeasurable]
  simpa only [f,difference,Real.norm_eq_abs] using Joint.integral_absolute
    (laggedJoint plan.stationary.chain plan.initial n) (fun a : Fin N => plan.reward[a.val])

/-- The absolute moment of each written correction is geometrically bounded
by admitted finite data, without an integrability or meeting-time premise. -/
theorem correction_absolute_bound {N : Nat} (plan : UnbiasedPlan N) (n : Nat) :
    (∫ bits, ‖correction plan n bits‖ ∂FairBitStream.measure) ≤
      ((2*rewardEnvelope (fun a : Fin N => plan.reward[a.val])*
        (plan.stationary.chain.rate^n*(productJoint (push plan.initial plan.stationary.chain.rows) plan.initial).cost
          plan.stationary.chain.metric.distance) : ℚ) : ℝ) := by
  rw [correction_absolute_expectation]
  exact_mod_cast lagged_absolute_geometric plan.stationary.chain plan.initial (fun a : Fin N => plan.reward[a.val]) n

end Stochastic.FiniteCoupling.LaggedTrajectory
