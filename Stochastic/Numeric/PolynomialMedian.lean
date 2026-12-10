-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.PolynomialMedian
public import Stochastic.Numeric.BinaryMean
@[expose] public section
namespace Stochastic.PolynomialMedian
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def numericBlock (b n : Nat) (hnq : n ≤ BinaryGenerator.cardinal)
    (data : Fin (2^b) → Numeric.Budget.Value) (words : EntropyVector.Words 1) : ℚ :=
  Numeric.IEEE.observed (BinaryMean.evaluate b MeanOps.floating n hnq (fun i => (data i).floating) words)

def numericEstimate {W : Nat} (half b n : Nat) (hnq : n ≤ BinaryGenerator.cardinal)
    (horizon : (2*half+1)*2 ≤ BinaryGenerator.cardinal)
    (data : Fin (2^b) → Numeric.Budget.Value) (source : EntropyVector.Words W) : ℚ :=
  evaluate half 1 horizon (fun _ => numericBlock b n hnq data) source

theorem numericBlock_bound (b : Nat) (hb : b ≤ 32) (n : Nat) (hnq : n ≤ BinaryGenerator.cardinal)
    (plan : Numeric.IEEE.MeanPlan n) (data : Fin (2^b) → Numeric.Budget.Value)
    (exact : Fin (2^b) → ℝ) (hrange : ∀ i, |(data i).represented| ≤ plan.range)
    (hinput : ∀ i, (data i).Related (exact i)) (hconversion : ∀ i, (data i).radius ≤ plan.conversion)
    (epsilon : ℝ) (he : 0 < epsilon) :
    BinaryMean.seedLaw {words | epsilon+(plan.radius : ℝ) ≤
      |(numericBlock b n hnq data words : ℝ)-populationMean exact|} ≤
      ENNReal.ofReal (populationVariance exact/((n : ℝ)*epsilon^2)) := by
  apply (measure_mono (show {words | epsilon+(plan.radius : ℝ) ≤
      |(numericBlock b n hnq data words : ℝ)-populationMean exact|} ⊆
      {words | epsilon ≤ |BinaryMean.evaluate b MeanOps.real n hnq exact words-populationMean exact|}
    from ?_)).trans (BinaryMean.chebyshev b hb n plan.positive hnq exact epsilon he)
  intro words hwords
  have herr := (BinaryMean.evaluate_roundoff b n hnq plan data exact hrange hinput hconversion words).2
  have htriangle := abs_sub_le (numericBlock b n hnq data words : ℝ)
    (BinaryMean.evaluate b MeanOps.real n hnq exact words) (populationMean exact)
  change epsilon+(plan.radius : ℝ) ≤ |(numericBlock b n hnq data words : ℝ)-populationMean exact| at hwords
  change epsilon ≤ |BinaryMean.evaluate b MeanOps.real n hnq exact words-populationMean exact|
  simp only [numericBlock,Numeric.IEEE.observed_cast] at htriangle hwords
  linarith

theorem numeric_ideal_error {W : Nat} (half b n m : Nat) (hb : b ≤ 32)
    (hnq : n ≤ BinaryGenerator.cardinal) (hm : 0 < m)
    (horizon : (2*half+1)*2 ≤ BinaryGenerator.cardinal) (hk : 2*m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (plan : Numeric.IEEE.MeanPlan n)
    (data : Fin (2^b) → Numeric.Budget.Value) (exact : Fin (2^b) → ℝ)
    (hrange : ∀ i, |(data i).represented| ≤ plan.range)
    (hinput : ∀ i, (data i).Related (exact i)) (hconversion : ∀ i, (data i).radius ≤ plan.conversion)
    (epsilon : ℝ) (he : 0 < epsilon)
    (hprecision : populationVariance exact/((n : ℝ)*epsilon^2) ≤ 1/4) :
    (EntropyVector.seedProgram W).law.toMeasure {words |
      epsilon+(plan.radius : ℝ) ≤ |(numericEstimate half b n hnq horizon data words : ℝ)-populationMean exact|} ≤
      ENNReal.ofReal (2*(24*(m : ℝ)/((2*half+1 : Nat) : ℝ))^m) := by
  apply ideal_error half 1 m hm horizon (by simpa only [Nat.mul_one] using hk) hbudget
    (fun _ => numericBlock b n hnq data) _ (epsilon+(plan.radius : ℝ))
  intro row
  exact (numericBlock_bound b hb n hnq plan data exact hrange hinput hconversion epsilon he).trans
    (ENNReal.ofReal_le_ofReal hprecision)

theorem numeric_source_error {W : Nat} (half b n m : Nat) (hb : b ≤ 32)
    (hnq : n ≤ BinaryGenerator.cardinal) (hm : 0 < m)
    (horizon : (2*half+1)*2 ≤ BinaryGenerator.cardinal) (hk : 2*m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (plan : Numeric.IEEE.MeanPlan n)
    (data : Fin (2^b) → Numeric.Budget.Value) (exact : Fin (2^b) → ℝ)
    (hrange : ∀ i, |(data i).represented| ≤ plan.range)
    (hinput : ∀ i, (data i).Related (exact i)) (hconversion : ∀ i, (data i).radius ≤ plan.conversion)
    (epsilon : ℝ) (he : 0 < epsilon)
    (hprecision : populationVariance exact/((n : ℝ)*epsilon^2) ≤ 1/4)
    (source : PMF (EntropyVector.Words W)) (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram W).law scale slack) :
    source.toOuterMeasure {words | epsilon+(plan.radius : ℝ) ≤
      |(numericEstimate half b n hnq horizon data words : ℝ)-populationMean exact|} ≤
      min 1 (scale*ENNReal.ofReal (2*(24*(m : ℝ)/((2*half+1 : Nat) : ℝ))^m)+slack) := by
  apply source_error half 1 m hm horizon (by simpa only [Nat.mul_one] using hk) hbudget
    (fun _ => numericBlock b n hnq data) _ (epsilon+(plan.radius : ℝ)) _ source scale slack hsource
  intro row
  exact (numericBlock_bound b hb n hnq plan data exact hrange hinput hconversion epsilon he).trans
    (ENNReal.ofReal_le_ofReal hprecision)

end Stochastic.PolynomialMedian
