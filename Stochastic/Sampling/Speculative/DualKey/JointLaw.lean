-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.DualKey.Execution
@[expose] public section

namespace Stochastic.Speculative
open MeasureTheory
open scoped ENNReal

/-- The complete result and actual query-count pair has the same law as
sequential execution. Disjoint key buffers change neither acceptance,
exhaustion nor the distribution of consumed bits. -/
theorem Plan.runDualWords_law {M : Nat} (plan : Plan M) :
    (EntropyVector.seedProgram (2*plan.words)).law.map plan.runDualWords =
      (BitProgram.evaluation (plan.pair.sampler plan.fuel)).law := by
  unfold Plan.runDualWords
  rw [DualPolynomialKeys.bind_law (fun left right => plan.runDualStages left right)]
  unfold Pair.sampler
  rw [BitProgram.evaluation_bind,Program.law_bind,
    ← BitProgram.word_law (plan.pair.draft.sampler plan.fuel) plan.single_word_budget,
    PMF.bind_map]
  congr 1
  funext left
  dsimp only [Plan.runDualStages,Function.comp_def]
  cases h : (BitProgram.fromWords (plan.pair.draft.sampler plan.fuel)
      plan.single_word_budget left).1 with
  | none =>
      dsimp only
      rw [Program.law_map,BitProgram.evaluation,Program.law_pure,PMF.pure_map]
      change (EntropyVector.seedProgram plan.words).law.map
        (Function.const (EntropyVector.Words plan.words) (none,(BitProgram.fromWords
          (plan.pair.draft.sampler plan.fuel) plan.single_word_budget left).2)) = _
      rw [PMF.map_const,BitProgram.appendCost,Nat.zero_add]

  | some i =>
      dsimp only
      rw [Program.law_map,← BitProgram.word_law (plan.pair.correction i plan.fuel)
        plan.single_word_budget,PMF.map_comp]
      congr 1
      funext right
      dsimp only [Function.comp_def,BitProgram.appendCost]
      rw [Nat.add_comm]

/-- All-event output bounds transfer through the same optional outcome law. -/
theorem Plan.runDualWords_output_approx {M : Nat} (plan : Plan M) :
    LawApproximation ((EntropyVector.seedProgram (2*plan.words)).law.map
      (fun source => (plan.runDualWords source).1.map Outcome.output))
      (plan.pair.target.pmf.map some) 1 (ENNReal.ofReal (budgetError M plan.fuel:ℝ)) := by
  have h := plan.pair.bounded_output_approx plan.fuel
  rw [budgetDefect_exact,← plan.runDualWords_value_law,PMF.map_comp] at h
  exact h

theorem Plan.dual_output_tv {M : Nat} (plan : Plan M) :
    tvDist ((EntropyVector.seedProgram (2*plan.words)).law.map
      (fun source => (plan.runDualWords source).1.map Outcome.output)).toMeasure
      (plan.pair.target.pmf.map some).toMeasure/2 ≤ (budgetError M plan.fuel:ℝ) :=
  LawApproximation.probability_tv_le _ (by exact_mod_cast budgetError_nonnegative M plan.fuel)
    plan.runDualWords_output_approx

noncomputable def Plan.dualAcceptanceLaw {M : Nat} (plan : Plan M) : PMF (Option Bool) :=
  (EntropyVector.seedProgram (2*plan.words)).law.map
    (fun source => (plan.runDualWords source).1.map Outcome.accepted)

/-- The entire optional acceptance flag law is unchanged by the two-vector
entropy partition, rather than only its probability at one threshold. -/
theorem Plan.dual_acceptance_eq {M : Nat} (plan : Plan M) :
    plan.dualAcceptanceLaw=plan.acceptanceLaw := by
  have h := congrArg (fun law : PMF (Option (Outcome M)) => law.map (fun result => result.map Outcome.accepted))
    (plan.runDualWords_value_law.trans plan.runWords_value_law.symm)
  simpa only [Plan.dualAcceptanceLaw,Plan.acceptanceLaw,PMF.map_comp,Function.comp_def] using h

theorem Plan.dual_acceptance_error {M : Nat} (plan : Plan M) :
    |(plan.dualAcceptanceLaw (some true)).toReal-((1-plan.pair.totalVariation:ℚ):ℝ)| ≤
      (budgetError M plan.fuel:ℝ) := by
  rw [plan.dual_acceptance_eq]
  exact plan.acceptance_error

end Stochastic.Speculative
