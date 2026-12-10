-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.Moments
public import Mathlib.Probability.Moments.Variance
@[expose] public section

namespace Stochastic.WatermarkVariance
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The proved mean bound improves the second moment envelope from 1024 to
32 without evaluating or assuming a distributional moment numerically. -/
theorem score_second_moment : BinaryMoments.wordProgram.expect
    (fun word => WatermarkScoreMean.data word^2) ≤ 32 := by
  have h := BinaryMoments.wordProgram.expect_mono (fun word =>
    show WatermarkScoreMean.data word^2 ≤ 32*WatermarkScoreMean.data word from by
      have h0 := WatermarkScoreMean.data_nonnegative word
      have h1 := (abs_le.mp (WatermarkScoreMean.data_bounded word)).2
      nlinarith)
  rw [Program.expect_mul] at h
  exact h.trans (by nlinarith [WatermarkScoreMean.mean_le_one])

theorem score_variance : variance WatermarkScoreMean.data BinaryMoments.wordProgram.law.toMeasure ≤ 32 := by
  have h := variance_le_expectation_sq (μ := BinaryMoments.wordProgram.law.toMeasure)
    (X := WatermarkScoreMean.data) (Measurable.of_discrete.aestronglyMeasurable)
  rw [← Program.expect_eq_integral] at h
  exact h.trans score_second_moment

/-- Every centered polynomial score coordinate has the same finite variance
bound, obtained from its actual marginal word law. -/
theorem coordinate_variance {W N : Nat} (hW : 0 < W) (hbudget : W*2 ≤ BinaryGenerator.cardinal)
    (points : Fin N → Fin BinaryGenerator.cardinal) (i : Fin N) :
    variance (BinaryMoments.observable (W := W) points (fun _ => WatermarkScoreMean.data) i)
      (EntropyVector.seedProgram W).law.toMeasure ≤ 32 := by
  have hword : (EntropyVector.seedProgram W).law.toMeasure.map
      (fun source => BinaryGenerator.seededIndex source (points i)) = BinaryMoments.wordProgram.law.toMeasure := by
    rw [PMF.toMeasure_map _ _ (BinaryGenerator.measurable_seededIndex (points i))]
    exact congrArg PMF.toMeasure (BinaryMoments.word_law hW hbudget (points i))
  have h := variance_map (μ := (EntropyVector.seedProgram W).law.toMeasure)
    (X := WatermarkScoreMean.data) (Y := fun source => BinaryGenerator.seededIndex source (points i))
    Measurable.of_discrete.aemeasurable (BinaryGenerator.measurable_seededIndex (points i)).aemeasurable
  rw [hword] at h
  unfold BinaryMoments.observable
  dsimp only
  have shifted := variance_sub_const (μ := (EntropyVector.seedProgram W).law.toMeasure)
    ((Measurable.of_discrete (f := WatermarkScoreMean.data)).comp
    (BinaryGenerator.measurable_seededIndex (points i))).aestronglyMeasurable
      (BinaryMoments.wordProgram.expect WatermarkScoreMean.data)
  simpa only [Function.comp_def] using! shifted.le.trans (h.symm.le.trans score_variance)

end Stochastic.WatermarkVariance
