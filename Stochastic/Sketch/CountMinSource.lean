-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountMinConcentration
public import Stochastic.Sketch.CountMinStreaming
public import Stochastic.Randomness.Approximation
@[expose] public section
namespace Stochastic.CountMin
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem measurable_wordFunction {n : Nat} {α : Type*} [MeasurableSpace α]
    (f : EntropyVector.Words n → α) : Measurable f := by
  have hm := (measurable_of_finite (fun digits : Fin (n*2) → Key =>
    f ((BinaryGenerator.wordEquiv n).symm digits))).comp (BinaryGenerator.measurable_wordEquiv n)
  simpa only [Function.comp_def,Equiv.symm_apply_apply] using hm

theorem source_minimum_error (rows b : Nat) (hrows : 0 < rows) (hb : b ≤ 32)
    (entries : List Update) (key : Key) (threshold : ℝ) (ht : 0 < threshold)
    (source : PMF (EntropyVector.Words (rows*1))) (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram (rows*1)).law scale slack) :
    source.toOuterMeasure {words |
      threshold ≤ (minimumQuery hrows (buildRows rows b words entries) key : ℝ)-
        (frequency key entries : ℝ)} ≤
      min 1 (scale*(ENNReal.ofReal (((mass entries : ℝ)-(frequency key entries : ℝ))/
        (((2^b : Nat) : ℝ)*threshold)))^rows+slack) := by
  apply hsource.transfer
  have hs : MeasurableSet {words : EntropyVector.Words (rows*1) |
      threshold ≤ (minimumQuery hrows (buildRows rows b words entries) key : ℝ)-
        (frequency key entries : ℝ)} := by
    exact measurableSet_le measurable_const
      (measurable_wordFunction (fun words =>
        (minimumQuery hrows (buildRows rows b words entries) key : ℝ)-(frequency key entries : ℝ)))
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs]
  exact minimum_error rows b hrows hb entries key threshold ht

theorem streaming_source_minimum_error (rows b : Nat) (hrows : 0 < rows) (hb : b ≤ 32)
    (entries : List Update) (key : Key) (threshold : ℝ) (ht : 0 < threshold)
    (source : PMF (EntropyVector.Words (rows*1))) (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram (rows*1)).law scale slack) :
    source.toOuterMeasure {words |
      threshold ≤ (minimumQuery hrows (runRows (initializeRows rows b words) entries) key : ℝ)-
        (frequency key entries : ℝ)} ≤
      min 1 (scale*(ENNReal.ofReal (((mass entries : ℝ)-(frequency key entries : ℝ))/
        (((2^b : Nat) : ℝ)*threshold)))^rows+slack) := by
  simp_rw [streaming_eq_buildRows]
  exact source_minimum_error rows b hrows hb entries key threshold ht source scale slack hsource

end Stochastic.CountMin
