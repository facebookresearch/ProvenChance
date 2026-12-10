-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.Mean
public import Stochastic.Numeric.Invariant
public import Stochastic.Analysis.Limits
public import Stochastic.Randomness.PairwiseNumeric

@[expose] public section

namespace StochasticTests.Numerical

open Stochastic MeasureTheory
open scoped ENNReal NNReal

example : Numeric.Budget.Count.checked 9007199254740993 = none := by decide +kernel

example (m : Nat) (hm : 0 < m) (data : Fin m → Numeric.Budget.Value) (exact : Fin m → ℝ)
    (hdata : ∀ i, (data i).Related (exact i)) (r : ℚ) (hr : ∀ i, (data i).radius ≤ r)
    (sumPlan divisionPlan : Numeric.Budget.Plan) (n : Nat) (hn : 0 < n)
    (count : Numeric.Budget.Count n) (ε : ℝ) (hε : 0 < ε) :
    (Numeric.Budget.estimate sumPlan divisionPlan n hn count m hm data).law.toMeasure
      {value | Numeric.Analysis.bad (populationMean exact) ε
        (Numeric.Budget.meanRadius sumPlan divisionPlan r) value} ≤
      ENNReal.ofReal (populationVariance exact/((n : ℝ)*ε^2)) :=
  Numeric.Budget.chebyshev sumPlan divisionPlan n hn count hm data exact hdata r hr ε hε

example (p : Program ℝ) (δ : ENNReal)
    (h : LawEnvelope (Probability.ofProgram p) (Probability.normal 0 1) δ) : 1 ≤ δ :=
  RandomnessLimits.finite_program_gaussian p 0 1 (by norm_num) δ h

example (S W : Nat) (hS : 0 < S) (hW : 0 < W) (f : Fin S → (Fin 2 → Fin W)) (δ : ENNReal)
    (h : LawEnvelope
      ((Probability.ofProgram (Program.uniform S hS)).map f Measurable.of_discrete)
      (Probability.ofProgram (Program.iid 2 (Program.uniform W hW))) δ) :
    1-(S : ENNReal)*((W : ENNReal)⁻¹)^2 ≤ δ :=
  RandomnessLimits.finite_seed_prefix S W 2 hS hW f δ h

example : Numeric.Budget.affineBudget (fun _ => 1) (fun _ => (1/1024 : ℚ)) 0 1000 = 125/128 := by
  rw [Numeric.Budget.affineBudget_additive]
  norm_num

example (p : Nat) [Fact p.Prime] (n : Nat) (hn : 0 < n) (hnp : n ≤ p)
    (count : Numeric.Budget.Count n) (data : Fin p → Numeric.Budget.Value) (exact : Fin p → ℝ)
    (hdata : ∀ i, (data i).Related (exact i)) (r : ℚ) (hr : ∀ i, (data i).radius ≤ r)
    (sumPlan divisionPlan : Numeric.Budget.Plan) (ε : ℝ) (hε : 0 < ε) :
    PairwiseGenerator.seedLaw {seed | Numeric.Analysis.bad (populationMean exact) ε
      (Numeric.Budget.meanRadius sumPlan divisionPlan r)
      (PairwiseGenerator.Budgeted.estimate sumPlan divisionPlan n hn hnp count data seed)} ≤
      ENNReal.ofReal (populationVariance exact/((n : ℝ)*ε^2)) :=
  PairwiseGenerator.Budgeted.chebyshev sumPlan divisionPlan n hn hnp count data exact hdata r hr ε hε

end StochasticTests.Numerical
