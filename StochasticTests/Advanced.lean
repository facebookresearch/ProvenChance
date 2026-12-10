-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import StochasticTests.Laws

@[expose] public section

namespace StochasticTests

open Stochastic MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable def coinBase : Stochastic.Probability Bool :=
  Stochastic.Probability.ofProgram Program.coin

def siteZero : DependentValue Bool Bool := DependentValue.sample 0
def siteOne : DependentValue Bool Bool := DependentValue.sample 1
def siteTwo : DependentValue Bool Bool := DependentValue.sample 2
def firstPair : DependentValue Bool (Bool × Bool) := siteZero.zip siteOne
def copiedSite : DependentValue Bool Bool := siteZero.map id measurable_id

theorem provenance_independence :
    IndepFun firstPair.realize siteTwo.realize (Tape.law coinBase) := by
  change IndepFun firstPair.realize siteTwo.realize (Measure.infinitePi (fun _ => coinBase.measure))
  stoch_independence

theorem copying_preserves_provenance : copiedSite.sites = siteZero.sites := rfl

theorem copied_provenance_overlaps : ¬ Disjoint siteZero.sites copiedSite.sites := by decide

/-- An overlap cannot be silently discharged by independence automation. -/
example (h : IndepFun siteZero.realize copiedSite.realize (Tape.law coinBase)) :
    IndepFun siteZero.realize copiedSite.realize (Tape.law coinBase) := by
  fail_if_success stoch_independence
  exact h

/-- Automation cannot certify an arbitrary real function without a hypothesis. -/
example (f : ℝ → ℝ) (h : Measurable f) : Measurable f := by
  fail_if_success (clear h; stoch_measurability)
  exact h

theorem small_word_rejection_failure :
    ((Rejection.bounded 2 8 (by decide) 3 (by decide)).law none).toReal = (1 / 16 : ℝ) := by
  rw [Rejection.bounded_failure]
  norm_num [ENNReal.toReal_pow, ENNReal.toReal_div]

theorem small_word_rejection_success :
    (Rejection.bounded 2 8 (by decide) 3 (by decide)).exactProb
      (fun result => result == some (⟨1, by decide⟩ : Fin 3)) = (5 / 16 : ℚ) := by
  simp only [Rejection.bounded, Rejection.one, Rejection.decode, Program.uniform,
    Program.map, Program.bind, Program.exactProb, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Program.exactProb, Fin.sum_univ_succ, Fin.sum_univ_zero]

theorem actual_sgd_is_mean :
    SGD.estimate GradientOps.rational 2 2 (by decide) twoPointData 100 =
      sampleMean MeanOps.rational 2 (by decide) 2 (by decide) twoPointData :=
  SGD.rational_eq_mean 2 (by decide) 2 (by decide) twoPointData 100

theorem actual_sgd_middle_probability :
    (SGD.estimate GradientOps.rational 2 2 (by decide) twoPointData 100).exactProb
      (fun x => x == 2) = 1 / 2 := by
  rw [actual_sgd_is_mean]
  exact_program

theorem actual_sgd_conditional_gradient (initial : ℝ) (n : Nat) :
    (Tape.law (SGD.samplingLaw 2 (by decide)))[SGD.gradient ![1, 3] initial n | Tape.history n] =ᵐ[
      Tape.law (SGD.samplingLaw 2 (by decide))]
      fun tape => SGD.process ![1, 3] initial n tape - 2 := by
  simpa only [two_point_population_mean] using SGD.gradient_unbiased (m := 2) (by decide) ![1, 3] initial n

theorem actual_sgd_strong_convergence (initial : ℝ) :
    ∀ᵐ tape ∂Tape.law (SGD.samplingLaw 2 (by decide)),
      Tendsto (fun n => SGD.process ![1, 3] initial n tape) atTop (𝓝 2) := by
  simpa only [two_point_population_mean] using SGD.strong_convergence (m := 2) (by decide) ![1, 3] initial

theorem actual_stopping_timeout_bound :
    (SGD.untilTolerance 20 2 (by decide) twoPointData 0 (1 / 2)).law.toOuterMeasure
      {r | r.halted = false} ≤ ENNReal.ofReal (1 / 5) := by
  have h := SGD.untilTolerance_timeout_bound 20 (by decide) 2 (by decide) twoPointData 0 (1/2)
    (by norm_num)
  norm_num [rationalDeviationBound, rationalPopulationVariance, rationalPopulationMean,
    twoPointData, Fin.sum_univ_two] at h ⊢
  exact h

theorem uniform_quantization_certificate :
    ∀ᵐ pair ∂(UnitUniform.coupling 100 (by decide)).joint.measure,
      |(pair.2 : ℝ) - pair.1| ≤ (1 / 100 : ℝ) := by
  simpa using UnitUniform.coupling_error 100 (by decide)

end StochasticTests
