-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Hybrid.Prepared
public import Stochastic.Sampling.Speculative.Gumbel.ReadLaw
@[expose] public section
namespace Stochastic.Speculative
open scoped ENNReal

def Plan.gumbelReadOutput {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n)
    (read : Except String ByteArray) : Except String (Option (Fin (n+1))) :=
  let interpreted : Except String (Option (Outcome (n+1)) × Nat) := do
    let bytes ← read
    let words ← EntropyVector.decode (n+1+plan.words) bytes
    return plan.runGumbelWords profile words
  interpreted.map (fun result => result.1.map Outcome.output)

def HybridPlan.wordCount {n : Nat} {target draft : Vector Float (n+1)}
    (hybrid : HybridPlan target draft) : Nat :=
  match hybrid.gumbel with
  | none => 2*hybrid.plan.toPlan.words
  | some _ => n+1+hybrid.plan.toPlan.words

def HybridPlan.readOutput {n : Nat} {target draft : Vector Float (n+1)}
    (hybrid : HybridPlan target draft) (read : Except String ByteArray) :
    Except String (Option (Fin (n+1))) :=
  match hybrid.gumbel with
  | none => hybrid.plan.toPlan.dualReadOutput read
  | some profile => hybrid.plan.toPlan.gumbelReadOutput profile.preparedScores read

/-- The selected numerical path determines its exact complete-reader law
and proved error budget. Reader/codec errors remain visible in that law. -/
theorem HybridPlan.reference_read_approx {n : Nat} {target draft : Vector Float (n+1)}
    (hybrid : HybridPlan target draft) :
    LawApproximation ((referenceRead hybrid.wordCount).map hybrid.readOutput)
      ((hybrid.plan.pair.target.pmf.map some).map Except.ok) 1
      (ENNReal.ofReal (hybrid.error : ℝ)) := by
  cases mode : hybrid.gumbel with
  | none =>
      have same : hybrid.readOutput=hybrid.plan.toPlan.dualReadOutput := by
        funext read
        simp only [HybridPlan.readOutput,mode]
      rw [same]
      simpa only [HybridPlan.wordCount,HybridPlan.error,mode] using
        hybrid.plan.toPlan.dual_reference_read_approx
  | some profile =>
      have weights : profile.weights=draft := hybrid.weights_match profile (by rw [mode];rfl)
      cases weights
      have same : hybrid.readOutput=profile.readOutput hybrid.plan := by
        funext read
        simp only [HybridPlan.readOutput,mode]
        rfl
      rw [same]
      simpa only [HybridPlan.wordCount,HybridPlan.error,mode] using
        profile.reference_read_approx hybrid.plan

theorem HybridPlan.actual_read_approx {n : Nat} {target draft : Vector Float (n+1)}
    (hybrid : HybridPlan target draft) (actual : PMF (Except String ByteArray)) (scale slack : ENNReal)
    (source : LawApproximation actual (referenceRead hybrid.wordCount) scale slack) :
    LawApproximation (actual.map hybrid.readOutput) ((hybrid.plan.pair.target.pmf.map some).map Except.ok) scale
      (slack+scale*ENNReal.ofReal (hybrid.error : ℝ)) := by
  have h := (source.map hybrid.readOutput).trans hybrid.reference_read_approx
  simpa only [mul_one] using h

end Stochastic.Speculative
