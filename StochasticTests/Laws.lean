-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Regression theorems about actual programs, including dependent sampling. -/

namespace StochasticTests

open Stochastic MeasureTheory ProbabilityTheory

def copiedCoin : Program (Bool × Bool) :=
  Program.coin.joint (fun a => Program.pure a)

def dependentDraw : Program (Fin 3 × Nat) :=
  (sample[3]).joint (fun i => (sample[i.val + 1]).map Fin.val)

def adaptiveRange : Program (Fin 3 × Nat) := do
  let i ← sample[3]
  let j ← sample[i.val + 1]
  return (i, j.val)

theorem adaptiveRange_eq_joint : adaptiveRange = dependentDraw := rfl

def twoPointData : Fin 2 → ℚ := ![1, 3]

macro "exact_program" : tactic =>
  `(tactic| (simp only [Program.coin, Program.pair, Program.joint, Program.uniform,
    Program.map, Program.bind, Program.exactProb, Program.foldSamples, sampleMean,
    MeanOps.rational, twoPointData, copiedCoin, dependentDraw, Fin.sum_univ_succ,
    Fin.sum_univ_zero]; norm_num))

theorem coin_probability : Program.coin.exactProb id = 1 / 2 := by exact_program

theorem independent_coins_probability :
    (Program.pair Program.coin Program.coin).exactProb (fun x => x.1 && x.2) = 1 / 4 :=
  by exact_program

theorem copied_coin_probability : copiedCoin.exactProb (fun x => x.1 && x.2) = 1 / 2 :=
  by exact_program

theorem copied_coin_has_no_off_diagonal :
    copiedCoin.exactProb (fun x => x.1 != x.2) = 0 := by exact_program

theorem dependent_draw_probability :
    dependentDraw.exactProb (fun x => x.1.val == 1 && x.2 == 0) = 1 / 6 := by exact_program

theorem dependent_draw_normalized : dependentDraw.exactProb (fun _ => true) = 1 :=
  Program.exactProb_true _

theorem exact_mean_middle_probability :
    (sampleMean MeanOps.rational 2 (by decide) 2 (by decide) twoPointData).exactProb
      (fun x => x == 2) = 1 / 2 := by exact_program

theorem exact_mean_endpoint_probability :
    (sampleMean MeanOps.rational 2 (by decide) 2 (by decide) twoPointData).exactProb
      (fun x => x == 1) = 1 / 4 := by exact_program

theorem real_outputs_are_independent (p q : Program ℝ) :
    IndepFun Prod.fst Prod.snd (p.pair q).law.toMeasure :=
  Program.independent_pair p q

theorem real_iid_outputs_are_independent (p : Program ℝ) (n : Nat) :
    iIndepFun (fun i (values : Fin n → ℝ) => values i) (Program.iid n p).law.toMeasure :=
  Program.independent_iid n p

theorem dependent_conditional_law (p : Program Bool) (body : Bool → Program ℝ)
    (a : Bool) (b : ℝ) (ha : p.law a ≠ 0) :
    Program.conditionalMass p body a b = (body a).law b :=
  Program.conditionalMass_eq p body a ha b

theorem all_real_outputs_integrable (p : Program ℝ) :
    Integrable (fun x => x ^ 2) p.law.toMeasure := by stoch_integrability

theorem deviation_event_measurable (center threshold : ℝ) :
    MeasurableSet {x : ℝ | threshold ≤ |x - center|} := by stoch_measurability

theorem two_point_population_mean : populationMean (fun i : Fin 2 => (![1, 3] : Fin 2 → ℝ) i) = 2 := by
  norm_num [populationMean, Fin.sum_univ_two]

theorem two_point_population_variance :
    populationVariance (fun i : Fin 2 => (![1, 3] : Fin 2 → ℝ) i) = 1 := by
  norm_num [populationVariance, populationMean, Fin.sum_univ_two]

theorem actual_mean_variance :
    variance id (sampleMean MeanOps.real 10 (by decide) 2 (by decide) ![1, 3]).law.toMeasure =
      1 / 10 := by
  rw [sampleMean_variance]
  norm_num [populationVariance, populationMean, Fin.sum_univ_two]

theorem actual_rational_deviation_bound :
    (sampleMean MeanOps.rational 20 (by decide) 2 (by decide) twoPointData).law.toOuterMeasure
      {x : ℚ | (1 / 2 : ℝ) ≤ |(x : ℝ) - 2|} ≤ ENNReal.ofReal (1 / 5) := by
  have h := sampleMean_rational_chebyshev 20 (by decide) 2 (by decide) twoPointData
    (1 / 2) (by norm_num)
  norm_num [twoPointData, populationMean, populationVariance, Fin.sum_univ_two] at h ⊢
  exact h

end StochasticTests
