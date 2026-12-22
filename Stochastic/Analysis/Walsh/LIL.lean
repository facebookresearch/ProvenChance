-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.Walsh.Events
public import Stochastic.Analysis.Walsh.Growth
public import Stochastic.Analysis.Walsh.Marginals
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
@[expose] public section

namespace Stochastic.WalshTimeline
open MeasureTheory ProbabilityTheory Filter

theorem lil_failure_at_spikes (ω : Source) (infinitely : ∀ K : Nat, ∃ k, K ≤ k ∧ spike k ω)
    (C : ℝ) (nonnegative : 0 ≤ C) (N : Nat) :
    ∃ n : Nat, N ≤ n ∧ C * WalshGrowth.width n < |(prefixSum n ω : ℝ)| := by
  obtain ⟨K, cutoff⟩ := WalshGrowth.cutoff C nonnegative
  obtain ⟨k, ordered, active⟩ := infinitely (max K N)
  have above_cutoff : K ≤ k := (le_max_left K N).trans ordered
  have above_time : N ≤ k := (le_max_right K N).trans ordered
  have previous : WalshSchedule.before k ≤ WalshSchedule.horizon k := by
    change WalshSchedule.before k ≤ WalshSchedule.before (k+1)
    rw [WalshSchedule.before_succ]
    omega
  rcases spike_checkpoint k ω active with first | second
  · refine ⟨WalshSchedule.before k, above_time.trans (WalshSchedule.before_lower k), ?_⟩
    have small := cutoff k above_cutoff (WalshSchedule.before k) previous
    have bound : (2 : ℝ)^k ≤ 2 * |(prefixSum (WalshSchedule.before k) ω : ℝ)| := by
      exact_mod_cast first
    linarith
  · refine ⟨WalshSchedule.before (k+1),
      above_time.trans ((Nat.le_succ k).trans (WalshSchedule.before_lower (k+1))), ?_⟩
    have small := cutoff k above_cutoff (WalshSchedule.before (k+1)) (Nat.le_refl _)
    have bound : (2 : ℝ)^k ≤ 2 * |(prefixSum (WalshSchedule.before (k+1)) ω : ℝ)| := by
      exact_mod_cast second
    linarith

/-- A concrete three-wise Rademacher ensemble has normalized partial sums
larger than every fixed multiple of the LIL width at arbitrarily late
times, on a measurable probability-one set. The probability-one premise is
derived from the actual level laws by the second Borel-Cantelli lemma. -/
theorem lil_counterexample :
    LimitedIndependent 3 timedReal measure ∧
    (∀ n, Integrable (timedReal n) measure) ∧
    (∀ n, (∫ ω, timedReal n ω ∂measure) = 0) ∧
    (∀ n ω, timedReal n ω ^ 2 = 1) ∧
    ∃ E : Set Source, MeasurableSet E ∧ measure E = 1 ∧
      ∀ ω ∈ E, ∀ C : ℝ, 0 ≤ C → ∀ N : Nat,
        ∃ n : Nat, N ≤ n ∧ C * WalshGrowth.width n < |(prefixSum n ω : ℝ)| := by
  refine ⟨limited_independent, timedReal_integrable, mean_zero, square_one,
    limsup spikeSet atTop, MeasurableSet.measurableSet_limsup spikeSet_measurable,
    infinitely_many_spikes, ?_⟩
  intro ω member C nonnegative N
  exact lil_failure_at_spikes ω ((limsup_iff ω).mp member) C nonnegative N

/-- The same probability-one construction violates the ordinary shifted
iterated-logarithm width, which is bounded by the positive small-time width
used in `lil_counterexample`. -/
theorem ordinary_lil_counterexample :
    ∃ E : Set Source, MeasurableSet E ∧ measure E = 1 ∧
      ∀ ω ∈ E, ∀ C : ℝ, 0 ≤ C → ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log ((n : ℝ)+16))) < |(prefixSum n ω : ℝ)| := by
  obtain ⟨E, measurable, mass, failure⟩ := lil_counterexample.2.2.2.2
  refine ⟨E, measurable, mass, ?_⟩
  intro ω member C nonnegative N
  obtain ⟨n, late, big⟩ := failure ω member C nonnegative N
  exact ⟨n, late, (mul_le_mul_of_nonneg_left (WalshGrowth.ordinary_width_le n) nonnegative).trans_lt big⟩

end Stochastic.WalshTimeline
