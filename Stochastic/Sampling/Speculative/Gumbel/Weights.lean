-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Gumbel.Law
public import Stochastic.Sampling.Gumbel.Weights.Law
public import Stochastic.Randomness.LawApproxOfReal
@[expose] public section
namespace Stochastic.GumbelWeights
open Set MeasureTheory
open scoped ENNReal

theorem Profile.error_nonnegative {n : Nat} (profile : Profile n) : 0≤errorBudget profile := by
  have h := profile.output_event_bound ∅
  simp only [measureReal_empty,sub_self,abs_zero] at h
  exact Rat.cast_nonneg.mp h

/-- The proposal certificate is derived from correctly rounded native log
weights and the full word law; callers supply no assumed sampler defect. -/
theorem Profile.proposal_approx {n : Nat} (profile : Profile n) {target : Vector Float (n+1)}
    (plan : Speculative.FloatPlan target profile.weights) :
    LawApproximation (GumbelMidpoint.kernel profile.logits).law plan.pair.draft.pmf 1
      (ENNReal.ofReal (errorBudget profile : ℝ)) := by
  apply LawApproximation.of_real_event_absolute _ (Rat.cast_nonneg.mpr profile.error_nonnegative)
  intro event
  have h := profile.output_event_bound event
  rwa [profile.ideal_draft_law plan] at h

def Profile.speculativeError {n : Nat} (profile : Profile n) (fuel : Nat) : ℚ :=
  Speculative.gumbelSpeculativeError (n+1) fuel (errorBudget profile)

/-- Both key buffers drive the actual proposal/correction implementation.
The output approximates the target's exact stored normalized weights with
one log/Gumbel defect and the computed correction exhaustion allowance. -/
theorem Profile.speculative_output_tv {n : Nat} (profile : Profile n) {target : Vector Float (n+1)}
    (plan : Speculative.FloatPlan target profile.weights) :
    tvDist (plan.toPlan.gumbelOutputLaw profile.preparedScores).toMeasure
      (plan.pair.target.pmf.map some).toMeasure/2≤(profile.speculativeError plan.fuel : ℝ) :=
  plan.toPlan.gumbel_output_tv profile.preparedScores (errorBudget profile) profile.error_nonnegative
    (profile.proposal_approx plan)

theorem Profile.speculative_acceptance_error {n : Nat} (profile : Profile n) {target : Vector Float (n+1)}
    (plan : Speculative.FloatPlan target profile.weights) :
    |(plan.toPlan.gumbelAcceptanceLaw profile.preparedScores (some true)).toReal-
      ((1-plan.pair.totalVariation : ℚ) : ℝ)|≤(profile.speculativeError plan.fuel : ℝ) :=
  plan.toPlan.gumbel_acceptance_error profile.preparedScores (errorBudget profile) profile.error_nonnegative
    (profile.proposal_approx plan)

theorem Profile.speculative_error_vocabulary_bound {n : Nat} (profile : Profile n) (fuel : Nat) :
    profile.speculativeError fuel≤(1 : ℚ)/50000+((n+1 : Nat) : ℚ)/2^fuel := by
  unfold Profile.speculativeError Speculative.gumbelSpeculativeError
  have h := profile.error_budget_bound
  linarith

end Stochastic.GumbelWeights
