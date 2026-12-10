-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Plan
public import Stochastic.Randomness.TotalVariation
@[expose] public section

namespace Stochastic.CFTP
open MeasureTheory
open scoped ENNReal

def Plan.rawError {N L : Nat} (plan : Plan N L) : ℚ :=
  (plan.budget : ℚ)*((L-1 : Nat) : ℚ)/(2^plan.fuel : ℚ)+
    (plan.kernel.failureMass plan.positive)^plan.budget

theorem Plan.rawError_nonnegative {N L : Nat} (plan : Plan N L) : 0 ≤ plan.rawError := by
  have h := plan.kernel.failureMass_nonnegative plan.positive
  unfold Plan.rawError
  positivity

theorem Plan.errorBound_nonnegative {N L : Nat} (plan : Plan N L) : 0 ≤ plan.errorBound :=
  le_min (by norm_num) plan.rawError_nonnegative

theorem Plan.rawError_exact {N L : Nat} (plan : Plan N L) :
    (plan.budget : ENNReal)*ENNReal.ofReal (((L-1:Nat):ℝ)/2^plan.fuel)+
      (ENNReal.ofReal (plan.kernel.failureMass plan.positive : ℝ))^plan.budget =
        ENNReal.ofReal (plan.rawError : ℝ) := by
  have hq : (0 : ℝ) ≤ (plan.kernel.failureMass plan.positive : ℝ) := by
    exact_mod_cast plan.kernel.failureMass_nonnegative plan.positive
  have hd : (0 : ℝ) ≤ (plan.budget : ℝ)*(((L-1:Nat):ℝ)/2^plan.fuel) := by positivity
  rw [← ENNReal.ofReal_natCast plan.budget,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg plan.budget),
    ← ENNReal.ofReal_pow hq plan.budget,← ENNReal.ofReal_add hd (pow_nonneg hq _)]
  congr 1
  unfold Plan.rawError
  push_cast
  ring

theorem Plan.fromWords_law {N L : Nat} (plan : Plan N L) :
    (EntropyVector.seedProgram plan.words).law.map (fun words => (plan.fromWords words).1) =
      (BitProgram.program plan.sampler).law := BitProgram.word_value_law _ _

/-- Every event, including exhaustion, is bounded by the actual executable
rational coefficient displayed by the native plan. -/
theorem Plan.fromWords_event_bound {N L : Nat} (plan : Plan N L) (event : Set (Option (Fin N))) :
    ((EntropyVector.seedProgram plan.words).law.map (fun words => (plan.fromWords words).1)).toOuterMeasure event ≤
      (plan.initial.pmf.map some).toOuterMeasure event+ENNReal.ofReal (plan.errorBound : ℝ) := by
  have ha := plan.kernel.bitSampler_approximation plan.initial plan.positive plan.stationary plan.fuel plan.budget
  rw [plan.rawError_exact] at ha
  rw [plan.fromWords_law]
  have he : ENNReal.ofReal (plan.errorBound : ℝ) = min 1 (ENNReal.ofReal (plan.rawError : ℝ)) := by
    unfold Plan.errorBound Plan.rawError
    push_cast
    rw [ENNReal.ofReal_min,ENNReal.ofReal_one]
  rw [he]
  by_cases h : ENNReal.ofReal (plan.rawError : ℝ) ≤ 1
  · rw [min_eq_right h]
    simpa only [one_mul,Plan.sampler] using ha.event_bound event
  · rw [min_eq_left (le_of_not_ge h)]
    exact (LawApproximation.probability_le_one _ _).trans (le_add_of_nonneg_left (by positivity))

theorem Plan.fromWords_approximation {N L : Nat} (plan : Plan N L) :
    LawApproximation ((EntropyVector.seedProgram plan.words).law.map (fun words => (plan.fromWords words).1))
      (plan.initial.pmf.map some) 1 (ENNReal.ofReal (plan.errorBound : ℝ)) := by
  constructor
  intro event
  simpa only [one_mul] using plan.fromWords_event_bound event

theorem Plan.fromWords_tv {N L : Nat} (plan : Plan N L) :
    tvDist ((EntropyVector.seedProgram plan.words).law.map (fun words => (plan.fromWords words).1)).toMeasure
      (plan.initial.pmf.map some).toMeasure/2 ≤ (plan.errorBound : ℝ) :=
  LawApproximation.probability_tv_le _ (by exact_mod_cast plan.errorBound_nonnegative)
    plan.fromWords_approximation

end Stochastic.CFTP
