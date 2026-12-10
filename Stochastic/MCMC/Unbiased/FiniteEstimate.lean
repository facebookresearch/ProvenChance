-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.Expectation
public import Stochastic.MCMC.Unbiased.FaithfulStream
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory
open MeasureTheory
open scoped BigOperators

noncomputable def initialQQ {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) : ℚ :=
  match firstState plan bits with
  | none => 0
  | some a => plan.reward[a.val]

noncomputable def correctionQQ {N : Nat} (plan : UnbiasedPlan N) (n : Nat) (bits : Nat → Bool) : ℚ :=
  match (trajectory plan n bits).1 with
  | none => 0
  | some pair => plan.reward[pair.1.val]-plan.reward[pair.2.val]

/-- Exact rational accumulator of the written loop, including its initial
lagged pair. Values on null divergence are analysis observables only. -/
noncomputable def partialQQ {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) : Nat → ℚ
  | 0 => initialQQ plan bits+correctionQQ plan 0 bits
  | n+1 => partialQQ plan bits n+correctionQQ plan (n+1) bits

theorem initialQQ_cast {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) :
    (initialQQ plan bits : ℝ)=initialReward plan bits := by
  cases h : firstState plan bits with
  | none => simp only [initialQQ,h,initialReward,Function.comp_apply,rewardValue,Rat.cast_zero]
  | some a => simp only [initialQQ,h,initialReward,Function.comp_apply,rewardValue]

theorem correctionQQ_cast {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) (n : Nat) :
    (correctionQQ plan n bits : ℝ)=correction plan n bits := by
  cases h : (trajectory plan n bits).1 with
  | none => simp only [correctionQQ,h,correction,difference,Rat.cast_zero]
  | some pair => simp only [correctionQQ,h,correction,difference]

theorem partialQQ_cast {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) (n : Nat) :
    (partialQQ plan bits n : ℝ)=initialReward plan bits+∑ i ∈ Finset.range (n+1),correction plan i bits := by
  induction n with
  | zero => simp only [partialQQ,Rat.cast_add,initialQQ_cast,correctionQQ_cast,Finset.sum_range_succ,
      Finset.range_zero,Finset.sum_empty,zero_add]
  | succ n ih =>
    rw [partialQQ,Rat.cast_add,ih,correctionQQ_cast,Finset.sum_range_succ (fun i => correction plan i bits) (n+1)]
    ring

/-- A pointwise faithful trajectory stays met at every later index. -/
theorem met_later {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (faithful : ∀ n, met (trajectory plan n bits).1 → met (trajectory plan (n+1) bits).1)
    (n bigger : Nat) (meeting : met (trajectory plan n bits).1) (order : n≤bigger) :
    met (trajectory plan bigger bits).1 := by
  apply Nat.le_induction (motive := fun j _ => met (trajectory plan j bits).1) meeting ?_ bigger order
  intro j _ ih
  exact faithful j ih

/-- At any meeting index the exact finite accumulator equals the full
integrable estimator; all later corrections are proved zero. -/
theorem estimate_eq_partialQQ {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (faithful : ∀ n, met (trajectory plan n bits).1 → met (trajectory plan (n+1) bits).1)
    (n : Nat) (meeting : met (trajectory plan n bits).1) :
    estimate plan bits=(partialQQ plan bits n : ℝ) := by
  rw [partialQQ_cast]
  change initialReward plan bits+∑' i,correction plan i bits=_
  congr 1
  apply tsum_eq_sum
  intro i outside
  have hi : n ≤ i := by simp only [Finset.mem_range] at outside; omega
  exact correction_zero_of_met plan bits i (met_later plan bits faithful n i meeting hi)

/-- The full series almost surely equals a finite, exact rational value. -/
theorem estimate_finite_almost_sure {N : Nat} (plan : UnbiasedPlan N) :
    ∀ᵐ bits ∂FairBitStream.measure, ∃ n, met (trajectory plan n bits).1 ∧
      estimate plan bits=(partialQQ plan bits n : ℝ) := by
  filter_upwards [meeting_almost_sure plan,meeting_persists plan] with bits meeting faithful
  rcases meeting with ⟨n,hn⟩
  exact ⟨n,hn,estimate_eq_partialQQ plan bits faithful n hn⟩

end Stochastic.FiniteCoupling.LaggedTrajectory
