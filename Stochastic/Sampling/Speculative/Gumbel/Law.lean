-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Gumbel.Execution
public import Stochastic.Sampling.Speculative.AcceptanceError
@[expose] public section
namespace Stochastic.Speculative
open MeasureTheory
open scoped ENNReal

noncomputable def Plan.gumbelValueLaw {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n) :
    PMF (Option (Outcome (n+1))) :=
  (EntropyVector.seedProgram (n+1+plan.words)).law.map (fun words => (plan.runGumbelWords profile words).1)

theorem Plan.gumbel_value_law {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n) :
    plan.gumbelValueLaw profile=(GumbelMidpoint.kernel profile.values).law.bind
      (fun draft => (BitProgram.program (plan.pair.correction draft plan.fuel)).law) := by
  have h := congrArg (fun p => p.map Prod.fst) (plan.runGumbelWords_law profile)
  rw [PMF.map_comp] at h
  change plan.gumbelValueLaw profile=_ at h
  rw [h,Plan.gumbelSequential,Program.law_bind,PMF.map_bind]
  congr 1
  funext draft
  exact (Program.law_map (BitProgram.evaluation (plan.pair.correction draft plan.fuel)) Prod.fst).symm

/-- A certified proposal-law defect adds once to the correction's actual
exhaustion error, irrespective of the vocabulary cardinality or key split. -/
theorem Plan.gumbel_approx {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n)
    (slack : ENNReal)
    (proposal : LawApproximation (GumbelMidpoint.kernel profile.values).law plan.pair.draft.pmf 1 slack) :
    LawApproximation (plan.gumbelValueLaw profile) plan.pair.exactLaw 1
      (slack+ENNReal.ofReal (((n+1 : Nat) : ℝ)/2^plan.fuel)) := by
  rw [plan.gumbel_value_law]
  exact LawApproximation.bind_finite proposal (fun draft => plan.pair.correction_approx draft plan.fuel)

noncomputable def Plan.gumbelOutputLaw {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n) :
    PMF (Option (Fin (n+1))) := (plan.gumbelValueLaw profile).map (fun result => result.map Outcome.output)

noncomputable def Plan.gumbelAcceptanceLaw {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n) :
    PMF (Option Bool) := (plan.gumbelValueLaw profile).map (fun result => result.map Outcome.accepted)

def gumbelSpeculativeError (entries fuel : Nat) (proposalError : ℚ) : ℚ :=
  proposalError+(entries : ℚ)/2^fuel

theorem gumbelSpeculativeError_real (entries fuel : Nat) (error : ℚ) :
    (gumbelSpeculativeError entries fuel error : ℝ)=(error : ℝ)+(entries : ℝ)/2^fuel := by
  simp only [gumbelSpeculativeError,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]

theorem Plan.gumbel_output_approx {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n)
    (error : ℚ) (nonnegative : 0≤error)
    (proposal : LawApproximation (GumbelMidpoint.kernel profile.values).law plan.pair.draft.pmf 1 (ENNReal.ofReal (error : ℝ))) :
    LawApproximation (plan.gumbelOutputLaw profile) (plan.pair.target.pmf.map some) 1
      (ENNReal.ofReal (gumbelSpeculativeError (n+1) plan.fuel error : ℝ)) := by
  have h := (plan.gumbel_approx profile _ proposal).map (fun result => result.map Outcome.output)
  change LawApproximation _ plan.pair.outputLaw 1 _ at h
  rw [plan.pair.outputLaw_exact,← ENNReal.ofReal_add (Rat.cast_nonneg.mpr nonnegative) (by positivity)] at h
  change LawApproximation (plan.gumbelOutputLaw profile) (plan.pair.target.pmf.map some) 1 _ at h
  rw [gumbelSpeculativeError_real]
  exact h

theorem Plan.gumbel_output_tv {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n)
    (error : ℚ) (nonnegative : 0≤error)
    (proposal : LawApproximation (GumbelMidpoint.kernel profile.values).law plan.pair.draft.pmf 1 (ENNReal.ofReal (error : ℝ))) :
    tvDist (plan.gumbelOutputLaw profile).toMeasure (plan.pair.target.pmf.map some).toMeasure/2≤
      (gumbelSpeculativeError (n+1) plan.fuel error : ℝ) :=
  LawApproximation.probability_tv_le _ (by unfold gumbelSpeculativeError; push_cast; positivity)
    (plan.gumbel_output_approx profile error nonnegative proposal)

/-- The actual independent-key acceptance flag is within the same computed
budget of maximal-coupling acceptance for the stored rational vectors. -/
theorem Plan.gumbel_acceptance_error {n : Nat} (plan : Plan (n+1)) (profile : GumbelMidpoint.PreparedScores n)
    (error : ℚ) (nonnegative : 0≤error)
    (proposal : LawApproximation (GumbelMidpoint.kernel profile.values).law plan.pair.draft.pmf 1 (ENNReal.ofReal (error : ℝ))) :
    |(plan.gumbelAcceptanceLaw profile (some true)).toReal-((1-plan.pair.totalVariation : ℚ) : ℝ)|≤
      (gumbelSpeculativeError (n+1) plan.fuel error : ℝ) := by
  have h := (plan.gumbel_approx profile _ proposal).map (fun result => result.map Outcome.accepted)
  change LawApproximation (plan.gumbelAcceptanceLaw profile) plan.pair.acceptanceLaw 1 _ at h
  rw [← ENNReal.ofReal_add (Rat.cast_nonneg.mpr nonnegative) (by positivity)] at h
  rw [← gumbelSpeculativeError_real] at h
  have bound := LawApproximation.atom_abs_le _ (by unfold gumbelSpeculativeError; push_cast; positivity) h (some true)
  rw [plan.pair.acceptance_maximal] at bound
  have reference_nonnegative : (0 : ℝ)≤((1-plan.pair.totalVariation : ℚ) : ℝ) := by
    rw [← plan.pair.acceptance_eq_one_sub_tv]
    exact Rat.cast_nonneg.mpr (Finset.sum_nonneg (fun i _ => plan.pair.overlap_nonnegative i))
  rwa [ENNReal.toReal_ofReal reference_nonnegative] at bound

end Stochastic.Speculative
