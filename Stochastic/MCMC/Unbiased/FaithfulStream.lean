-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.MeetingTail
public import Stochastic.MCMC.PathCoupling.Faithful
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- The admitted path coupling has no off-diagonal mass after meeting. -/
theorem diagonal_nonmeeting_zero {N : Nat} (plan : UnbiasedPlan N) (a : Fin N) :
    (plan.stationary.chain.coupling a a).nonmeeting=0 := by
  unfold Joint.nonmeeting
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  by_cases h : x≠y
  · rw [ite_eq_left h,plan.stationary.chain.coupling_faithful a x y h]
  · rw [ite_eq_right h]

/-- An actual cached DDG draw from a diagonal coupling meets almost surely. -/
theorem diagonal_step_meets {N : Nat} (plan : UnbiasedPlan N) (a : Fin N) :
    ∀ᵐ bits ∂FairBitStream.measure, met (BitStream.output plan.stationary.chain (some (a,a)) bits) := by
  rw [ae_iff]
  have outputMeasurable : Measurable (BitStream.output plan.stationary.chain (some (a,a))) :=
    BitStream.measurable_output _ _
  have event : MeasurableSet {value : Option (Fin N × Fin N) | ¬met value} := (Set.to_countable _).measurableSet
  have h := congrArg (fun measure : Measure (Option (Fin N × Fin N)) => measure {value | ¬met value})
    (BitStream.output_law plan.stationary.chain (some (a,a)))
  rw [Measure.map_apply outputMeasurable event] at h
  change FairBitStream.measure {bits | ¬met (BitStream.output plan.stationary.chain (some (a,a)) bits)}=
    ((plan.stationary.chain.coupling a a).pmf.map some).toMeasure {value | ¬met value} at h
  rw [← PMF.toMeasure_map some _ (measurable_of_countable some),
    Measure.map_apply (measurable_of_countable some) event] at h
  change FairBitStream.measure {bits | ¬met (BitStream.output plan.stationary.chain (some (a,a)) bits)}=
    (plan.stationary.chain.coupling a a).pmf.toMeasure {pair | pair.1≠pair.2} at h
  rw [Joint.nonmeeting_measure,diagonal_nonmeeting_zero,Rat.cast_zero,ENNReal.ofReal_zero] at h
  exact h

/-- Adaptive evolution retains a genuinely fresh suffix at every step. -/
theorem source_fresh {N : Nat} (plan : UnbiasedPlan N) (n : Nat) :
    FairBitStream.measure.map (fun bits => (trajectory plan n bits).2)=FairBitStream.measure :=
  (AdaptiveMarkovStream.regenerative FairBitStream.measure (initialState plan) (initialSource plan)
    (BitStream.output plan.stationary.chain) (BitStream.suffix plan.stationary.chain)
    (measurable_initialState plan) (measurable_initialSource plan)
    (BitStream.measurable_output plan.stationary.chain) (BitStream.measurable_suffix plan.stationary.chain)
    (fresh plan).1 (fresh plan).2 (BitStream.suffix_law plan.stationary.chain)
    (BitStream.independent plan.stationary.chain) n).1

/-- No extra faithful-coupling hypothesis is supplied: the checked metric
contraction and actual DDG source law prove persistence after meeting. -/
theorem meeting_persists {N : Nat} (plan : UnbiasedPlan N) :
    ∀ᵐ bits ∂FairBitStream.measure, ∀ n, met (trajectory plan n bits).1 → met (trajectory plan (n+1) bits).1 := by
  rw [ae_all_iff]
  intro n
  have good : ∀ᵐ source ∂FairBitStream.measure, ∀ a : Fin N,
      met (BitStream.output plan.stationary.chain (some (a,a)) source) :=
    ae_all_iff.mpr (diagonal_step_meets plan)
  have preserving : MeasurePreserving (fun bits => (trajectory plan n bits).2)
      FairBitStream.measure FairBitStream.measure :=
    ⟨measurable_snd.comp (measurable_trajectory plan n),source_fresh plan n⟩
  filter_upwards [preserving.quasiMeasurePreserving.ae good] with bits hGood current
  change met (BitStream.output plan.stationary.chain (trajectory plan n bits).1 (trajectory plan n bits).2)
  cases state : (trajectory plan n bits).1 with
  | none =>
    rw [state] at current
    exact False.elim current
  | some pair =>
    rcases pair with ⟨a,b⟩
    have equality : a=b := by simpa only [state,met] using current
    subst b
    exact hGood a

/-- Corrections vanish at and after meeting. -/
theorem correction_zero_of_met {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) (n : Nat)
    (meeting : met (trajectory plan n bits).1) : correction plan n bits=0 := by
  cases state : (trajectory plan n bits).1 with
  | none => rw [state] at meeting; exact False.elim meeting
  | some pair =>
    have equality : pair.1=pair.2 := by simpa only [state,met] using meeting
    change difference (fun a : Fin N => plan.reward[a.val]) (trajectory plan n bits).1=0
    rw [state]
    simp only [difference,equality,sub_self,Rat.cast_zero]

end Stochastic.FiniteCoupling.LaggedTrajectory
