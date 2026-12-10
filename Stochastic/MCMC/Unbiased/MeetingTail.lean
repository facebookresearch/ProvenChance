-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.Trajectory
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory
open MeasureTheory
open scoped ENNReal BigOperators

def met {N : Nat} : Option (Fin N × Fin N) → Prop
  | none => False
  | some pair => pair.1=pair.2

instance {N : Nat} (value : Option (Fin N × Fin N)) : Decidable (met value) := by
  cases value with
  | none => exact instDecidableFalse
  | some pair => exact inferInstanceAs (Decidable (pair.1=pair.2))

/-- The exact off-diagonal matrix mass is the nonmeeting event probability. -/
theorem Joint.nonmeeting_measure {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right) :
    joint.pmf.toMeasure {pair | pair.1≠pair.2}=ENNReal.ofReal (joint.nonmeeting : ℝ) := by
  classical
  have termNonnegative : ∀ a b : Fin N, (0 : ℚ) ≤ if a≠b then joint.weight a b else 0 := by
    intro a b
    split_ifs
    · exact joint.nonnegative a b
    · exact le_rfl
  rw [PMF.toMeasure_apply_fintype,Fintype.sum_prod_type]
  unfold Joint.nonmeeting
  rw [Rat.cast_sum,ENNReal.ofReal_sum_of_nonneg (fun a _ => by
    exact_mod_cast Finset.sum_nonneg (fun b _ => termNonnegative a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Rat.cast_sum,ENNReal.ofReal_sum_of_nonneg (fun b _ => by
    exact_mod_cast termNonnegative a b)]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a≠b
  · have member : (a,b) ∈ {pair : Fin N × Fin N | pair.1≠pair.2} := h
    simp only [Set.indicator_of_mem member,Joint.pmf_apply,ite_eq_left h]
  · have absent : (a,b) ∉ {pair : Fin N × Fin N | pair.1≠pair.2} := h
    simp only [Set.indicator_of_notMem absent,ite_eq_right h,Rat.cast_zero,ENNReal.ofReal_zero]

theorem nonmeeting_probability {N : Nat} (plan : UnbiasedPlan N) (n : Nat) :
    FairBitStream.measure {bits | ¬met (trajectory plan n bits).1}=
      ENNReal.ofReal ((laggedJoint plan.stationary.chain plan.initial n).nonmeeting : ℝ) := by
  have ms : Measurable (fun bits => (trajectory plan n bits).1) :=
    measurable_fst.comp (measurable_trajectory plan n)
  have event : MeasurableSet {value : Option (Fin N × Fin N) | ¬met value} := (Set.to_countable _).measurableSet
  have h := congrArg (fun measure : Measure (Option (Fin N × Fin N)) => measure {value | ¬met value}) (state_law plan n)
  rw [Measure.map_apply ms event,← PMF.toMeasure_map some _ (measurable_of_countable some),
    Measure.map_apply (measurable_of_countable some) event] at h
  change FairBitStream.measure {bits | ¬met (trajectory plan n bits).1}=
    (laggedJoint plan.stationary.chain plan.initial n).pmf.toMeasure {pair | pair.1≠pair.2} at h
  exact h.trans (Joint.nonmeeting_measure _)

def meetingCoefficient {N : Nat} (plan : UnbiasedPlan N) : ℚ :=
  (productJoint (push plan.initial plan.stationary.chain.rows) plan.initial).cost plan.stationary.chain.metric.distance

theorem nonmeeting_bound {N : Nat} (plan : UnbiasedPlan N) (n : Nat) :
    FairBitStream.measure {bits | ¬met (trajectory plan n bits).1} ≤
      ENNReal.ofReal (meetingCoefficient plan : ℝ)*ENNReal.ofReal (plan.stationary.chain.rate : ℝ)^n := by
  rw [nonmeeting_probability]
  have bound := ENNReal.ofReal_le_ofReal (Rat.cast_le (K := ℝ).mpr
    (iterateJoint_nonmeeting plan.stationary.chain
      (productJoint (push plan.initial plan.stationary.chain.rows) plan.initial) n))
  have hr : (0 : ℝ) ≤ plan.stationary.chain.rate := by exact_mod_cast plan.stationary.chain.rate_nonnegative
  change ENNReal.ofReal ((laggedJoint plan.stationary.chain plan.initial n).nonmeeting : ℝ) ≤
    ENNReal.ofReal (((plan.stationary.chain.rate^n*meetingCoefficient plan : ℚ) : ℝ)) at bound
  rw [Rat.cast_mul,Rat.cast_pow,ENNReal.ofReal_mul (pow_nonneg hr n),ENNReal.ofReal_pow hr n,mul_comm] at bound
  exact bound

/-- Meeting is almost surely finite for every admitted exact plan. The tail
is derived from sparse path contraction, not assumed for the estimator. -/
theorem meeting_almost_sure {N : Nat} (plan : UnbiasedPlan N) :
    ∀ᵐ bits ∂FairBitStream.measure, ∃ n, met (trajectory plan n bits).1 := by
  rw [ae_iff]
  simp only [not_exists]
  change FairBitStream.measure {bits | ∀ n, ¬met (trajectory plan n bits).1}=0
  have hr : ENNReal.ofReal (plan.stationary.chain.rate : ℝ)<1 :=
    ENNReal.ofReal_lt_one.mpr (by exact_mod_cast plan.stationary.chain.rate_contracting)
  apply ENNReal.eq_zero_of_le_mul_pow (ε := Real.toNNReal (meetingCoefficient plan : ℝ)) hr
  intro n
  exact (measure_mono (show {bits | ∀ j, ¬met (trajectory plan j bits).1} ⊆
    {bits | ¬met (trajectory plan n bits).1} from fun _ h => h n)).trans (nonmeeting_bound plan n)

end Stochastic.FiniteCoupling.LaggedTrajectory
