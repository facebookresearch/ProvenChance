-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.PolynomialBlocks
public import Stochastic.Statistics.LimitedMedian
@[expose] public section
namespace Stochastic.PolynomialMedian
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def evaluate {W : Nat} (half width : Nat)
    (horizon : (2*half+1)*(width*2) ≤ BinaryGenerator.cardinal)
    (estimate : Fin (2*half+1) → EntropyVector.Words width → ℚ)
    (source : EntropyVector.Words W) : ℚ :=
  let keys := PolynomialBlocks.materialize (2*half+1) width horizon source
  Statistics.median half (fun row => estimate row keys[row.val])

theorem evaluate_cast {W : Nat} (half width : Nat)
    (horizon : (2*half+1)*(width*2) ≤ BinaryGenerator.cardinal)
    (estimate : Fin (2*half+1) → EntropyVector.Words width → ℚ)
    (source : EntropyVector.Words W) :
    (evaluate half width horizon estimate source : ℝ)=
      Statistics.median half (fun row =>
        (estimate row (PolynomialBlocks.blocks (2*half+1) width horizon source row) : ℝ)) := by
  unfold evaluate
  rw [Statistics.median_map (fun value : ℚ => (value : ℝ))
    (fun _ _ => (Rat.cast_le (K := ℝ)).symm)]
  simp only [PolynomialBlocks.materialize_entry]

theorem ideal_error {W : Nat} (half width m : Nat) (hm : 0 < m)
    (horizon : (2*half+1)*(width*2) ≤ BinaryGenerator.cardinal)
    (hk : (2*m)*width ≤ W) (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (estimate : Fin (2*half+1) → EntropyVector.Words width → ℚ) (mean epsilon : ℝ)
    (hfail : ∀ row, (EntropyVector.seedProgram width).law.toMeasure
      {words | epsilon ≤ |(estimate row words : ℝ)-mean|} ≤ ENNReal.ofReal (1/4 : ℝ)) :
    (EntropyVector.seedProgram W).law.toMeasure {source |
      epsilon ≤ |(evaluate half width horizon estimate source : ℝ)-mean|} ≤
      ENNReal.ofReal (2*(24*(m : ℝ)/((2*half+1 : Nat) : ℝ))^m) := by
  let : Finite (EntropyVector.Words width) := PolynomialBlocks.finite_words width
  have hwidth : width ≤ W := by nlinarith [Nat.mul_le_mul_right width (by omega : 1 ≤ 2*m)]
  have hlaw (row : Fin (2*half+1)) : (EntropyVector.seedProgram W).law.toMeasure.map
      (fun source => PolynomialBlocks.blocks (2*half+1) width horizon source row)=
      (EntropyVector.seedProgram width).law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (PolynomialBlocks.measurable_block horizon row),
      PolynomialBlocks.marginal_law horizon row hwidth hbudget]
  simp_rw [evaluate_cast]
  exact LimitedMedian.median_rate half m hm (EntropyVector.seedProgram width)
    (fun row source => PolynomialBlocks.blocks (2*half+1) width horizon source row)
    (fun row => PolynomialBlocks.measurable_block horizon row)
    (PolynomialBlocks.limited_independent horizon hk hbudget) hlaw
    (fun row words => (estimate row words : ℝ)) mean epsilon hfail

theorem source_error {W : Nat} (half width m : Nat) (hm : 0 < m)
    (horizon : (2*half+1)*(width*2) ≤ BinaryGenerator.cardinal)
    (hk : (2*m)*width ≤ W) (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (estimate : Fin (2*half+1) → EntropyVector.Words width → ℚ) (mean epsilon : ℝ)
    (hfail : ∀ row, (EntropyVector.seedProgram width).law.toMeasure
      {words | epsilon ≤ |(estimate row words : ℝ)-mean|} ≤ ENNReal.ofReal (1/4 : ℝ))
    (source : PMF (EntropyVector.Words W)) (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram W).law scale slack) :
    source.toOuterMeasure {words | epsilon ≤ |(evaluate half width horizon estimate words : ℝ)-mean|} ≤
      min 1 (scale*ENNReal.ofReal (2*(24*(m : ℝ)/((2*half+1 : Nat) : ℝ))^m)+slack) := by
  apply hsource.transfer
  have hs : MeasurableSet {words : EntropyVector.Words W |
      epsilon ≤ |(evaluate half width horizon estimate words : ℝ)-mean|} := by
    let : Finite (EntropyVector.Words W) := PolynomialBlocks.finite_words W
    exact measurableSet_le measurable_const (measurable_of_finite _)
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs]
  exact ideal_error half width m hm horizon hk hbudget estimate mean epsilon hfail

end Stochastic.PolynomialMedian
