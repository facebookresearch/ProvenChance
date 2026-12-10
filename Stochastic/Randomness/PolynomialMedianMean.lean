-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.PolynomialMedian
public import Stochastic.Randomness.BinaryMeanAnalysis
@[expose] public section
namespace Stochastic.PolynomialMedian
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def meanEstimate {W : Nat} (half b n : Nat) (hnq : n ≤ BinaryGenerator.cardinal)
    (horizon : (2*half+1)*2 ≤ BinaryGenerator.cardinal) (data : Fin (2^b) → ℚ)
    (source : EntropyVector.Words W) : ℚ :=
  evaluate half 1 horizon (fun _ => BinaryMean.evaluate b MeanOps.rational n hnq data) source

theorem mean_ideal_error {W : Nat} (half b n m : Nat) (hb : b ≤ 32)
    (hn : 0 < n) (hnq : n ≤ BinaryGenerator.cardinal) (hm : 0 < m)
    (horizon : (2*half+1)*2 ≤ BinaryGenerator.cardinal) (hk : 2*m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (data : Fin (2^b) → ℚ)
    (epsilon : ℝ) (he : 0 < epsilon)
    (hprecision : populationVariance (fun i => (data i : ℝ))/((n : ℝ)*epsilon^2) ≤ 1/4) :
    (EntropyVector.seedProgram W).law.toMeasure {source |
      epsilon ≤ |(meanEstimate half b n hnq horizon data source : ℝ)-
        populationMean (fun i => (data i : ℝ))|} ≤
      ENNReal.ofReal (2*(24*(m : ℝ)/((2*half+1 : Nat) : ℝ))^m) := by
  apply ideal_error half 1 m hm horizon (by simpa only [Nat.mul_one] using hk) hbudget
    (fun _ => BinaryMean.evaluate b MeanOps.rational n hnq data) _ epsilon
  intro row
  exact (BinaryMean.rational_chebyshev b hb n hn hnq data epsilon he).trans
    (ENNReal.ofReal_le_ofReal hprecision)

theorem mean_source_error {W : Nat} (half b n m : Nat) (hb : b ≤ 32)
    (hn : 0 < n) (hnq : n ≤ BinaryGenerator.cardinal) (hm : 0 < m)
    (horizon : (2*half+1)*2 ≤ BinaryGenerator.cardinal) (hk : 2*m ≤ W)
    (hbudget : W*2 ≤ BinaryGenerator.cardinal) (data : Fin (2^b) → ℚ)
    (epsilon : ℝ) (he : 0 < epsilon)
    (hprecision : populationVariance (fun i => (data i : ℝ))/((n : ℝ)*epsilon^2) ≤ 1/4)
    (source : PMF (EntropyVector.Words W)) (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram W).law scale slack) :
    source.toOuterMeasure {words | epsilon ≤ |(meanEstimate half b n hnq horizon data words : ℝ)-
      populationMean (fun i => (data i : ℝ))|} ≤
      min 1 (scale*ENNReal.ofReal (2*(24*(m : ℝ)/((2*half+1 : Nat) : ℝ))^m)+slack) := by
  apply source_error half 1 m hm horizon (by simpa only [Nat.mul_one] using hk) hbudget
    (fun _ => BinaryMean.evaluate b MeanOps.rational n hnq data) _ epsilon _ source scale slack hsource
  intro row
  exact (BinaryMean.rational_chebyshev b hb n hn hnq data epsilon he).trans
    (ENNReal.ofReal_le_ofReal hprecision)

end Stochastic.PolynomialMedian
