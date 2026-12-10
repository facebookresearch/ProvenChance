-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Gumbel.Source
@[expose] public section
namespace Stochastic.GumbelWeights
open scoped ENNReal

def Profile.interpretRead {n : Nat} (profile : Profile n) {target : Vector Float (n+1)}
    (plan : Speculative.FloatPlan target profile.weights) (read : Except String ByteArray) :
    Except String (Option (Speculative.Outcome (n+1)) × Nat) := do
  let bytes ← read
  let words ← EntropyVector.decode (n+1+plan.toPlan.words) bytes
  return plan.toPlan.runGumbelWords profile.preparedScores words

@[simp] theorem Profile.interpretRead_encode {n : Nat} (profile : Profile n)
    {target : Vector Float (n+1)} (plan : Speculative.FloatPlan target profile.weights)
    (words : EntropyVector.Words (n+1+plan.toPlan.words)) :
    profile.interpretRead plan (.ok (EntropyVector.encode words))=
      .ok (plan.toPlan.runGumbelWords profile.preparedScores words) := by
  unfold Profile.interpretRead
  change (Except.ok (EntropyVector.encode words)).bind
    (fun bytes => (EntropyVector.decode (n+1+plan.toPlan.words) bytes).bind
      (fun words => Except.ok (plan.toPlan.runGumbelWords profile.preparedScores words)))=_
  rw [Except.bind,EntropyVector.decode_encode,Except.bind]

@[simp] theorem Profile.interpretRead_error {n : Nat} (profile : Profile n)
    {target : Vector Float (n+1)} (plan : Speculative.FloatPlan target profile.weights) (reason : String) :
    profile.interpretRead plan (.error reason)=.error reason := rfl

def Profile.readOutput {n : Nat} (profile : Profile n) {target : Vector Float (n+1)}
    (plan : Speculative.FloatPlan target profile.weights) (read : Except String ByteArray) :
    Except String (Option (Fin (n+1))) :=
  (profile.interpretRead plan read).map (fun result => result.1.map Speculative.Outcome.output)

theorem Profile.reference_read_approx {n : Nat} (profile : Profile n) {target : Vector Float (n+1)}
    (plan : Speculative.FloatPlan target profile.weights) :
    LawApproximation ((Speculative.referenceRead (n+1+plan.toPlan.words)).map (profile.readOutput plan))
      ((plan.pair.target.pmf.map some).map Except.ok) 1
      (ENNReal.ofReal (profile.speculativeError plan.fuel : ℝ)) := by
  have h := (plan.toPlan.gumbel_output_approx profile.preparedScores (errorBudget profile)
    profile.error_nonnegative (profile.proposal_approx plan)).map (Except.ok (ε := String))
  rw [Speculative.referenceRead,PMF.map_comp]
  have same : profile.readOutput plan ∘
      (fun source => (Except.ok (EntropyVector.encode source) : Except String ByteArray))=
      (Except.ok (ε := String)) ∘
        (fun source => (plan.toPlan.runGumbelWords profile.preparedScores source).1.map Speculative.Outcome.output) := by
    funext source
    simp only [Function.comp_def,Profile.readOutput,profile.interpretRead_encode,Except.map]
  rw [same,← PMF.map_comp]
  simpa only [Speculative.Plan.gumbelOutputLaw,Speculative.Plan.gumbelValueLaw,
    PMF.map_comp,Function.comp_def,Profile.speculativeError] using h

/-- All source outcomes, including explicit reader and length failures,
transfer through the exact decoder once. Failure is retained in the law. -/
theorem Profile.actual_read_approx {n : Nat} (profile : Profile n) {target : Vector Float (n+1)}
    (plan : Speculative.FloatPlan target profile.weights) (actual : PMF (Except String ByteArray))
    (scale slack : ENNReal)
    (source : LawApproximation actual (Speculative.referenceRead (n+1+plan.toPlan.words)) scale slack) :
    LawApproximation (actual.map (profile.readOutput plan)) ((plan.pair.target.pmf.map some).map Except.ok) scale
      (slack+scale*ENNReal.ofReal (profile.speculativeError plan.fuel : ℝ)) := by
  have h := (source.map (profile.readOutput plan)).trans (profile.reference_read_approx plan)
  simpa only [mul_one] using h

end Stochastic.GumbelWeights
