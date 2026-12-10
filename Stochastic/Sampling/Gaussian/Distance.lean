-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gaussian.Total
public import Stochastic.Randomness.Approximation
@[expose] public section
set_option exponentiation.threshold 4096
namespace Stochastic.GaussianQuantile
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def roundedLaw : PMF Float :=
  (gaussianSource.map (IEEEUniform.ieeeRounded .nearest)
    (IEEEOracleMeasurable.measurable_ieeeRounded .nearest)).measure.toPMF

theorem roundedLaw_toMeasure : roundedLaw.toMeasure =
    (gaussianReal 0 (1 : ℝ≥0)).map (IEEEUniform.ieeeRounded .nearest) := by
  rw [roundedLaw,Measure.toPMF_toMeasure]
  rfl

theorem total_law_approximation :
    LawApproximation totalProgram.law roundedLaw 1 (ENNReal.ofReal (1/2^128)) := by
  constructor
  intro s
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    roundedLaw_toMeasure,one_mul]
  exact total_event_upper s

theorem rounded_law_approximation :
    LawApproximation roundedLaw totalProgram.law 1 (ENNReal.ofReal (1/2^128)) := by
  constructor
  intro s
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    roundedLaw_toMeasure,one_mul]
  exact total_event_lower s

def distanceCertificate : LawCertificate totalProgram.law roundedLaw where
  scale := 1
  slack := 1/2^128
  scale_nonneg := by norm_num
  slack_nonneg := by positivity
  sound := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,ENNReal.ofReal_one]
      using total_law_approximation

theorem source_law_approximation (source : PMF (EntropyVector.Words 4))
    (scale slack : ENNReal)
    (hSource : LawApproximation source (EntropyVector.seedProgram 4).law scale slack) :
    LawApproximation (source.map totalOutput) roundedLaw scale
      (slack+scale*ENNReal.ofReal (1/2^128)) := by
  have h := hSource.map totalOutput
  rw [← totalProgram_law] at h
  simpa only [mul_one] using h.trans total_law_approximation

end Stochastic.GaussianQuantile
