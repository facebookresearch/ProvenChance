-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.BoundedIEEE.Law
public import Stochastic.Randomness.Approximation
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.BoundedIEEESampler
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def roundedLaw (cfg : Config) (model : Model cfg) : PMF Float :=
  (model.source.map (IEEEUniform.ieeeRounded .nearest)
    (IEEEOracleMeasurable.measurable_ieeeRounded .nearest)).measure.toPMF

theorem roundedLaw_toMeasure (cfg : Config) (model : Model cfg) :
    (roundedLaw cfg model).toMeasure = model.source.measure.map (IEEEUniform.ieeeRounded .nearest) := by
  rw [roundedLaw,Measure.toPMF_toMeasure]
  rfl

theorem total_law_approximation (cfg : Config) (model : Model cfg) :
    LawApproximation (totalProgram cfg).law (roundedLaw cfg model) 1
      (ENNReal.ofReal (1/2^128)) := by
  constructor
  intro s
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    roundedLaw_toMeasure,one_mul]
  exact total_event_upper cfg model s

theorem rounded_law_approximation (cfg : Config) (model : Model cfg) :
    LawApproximation (roundedLaw cfg model) (totalProgram cfg).law 1
      (ENNReal.ofReal (1/2^128)) := by
  constructor
  intro s
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    roundedLaw_toMeasure,one_mul]
  exact total_event_lower cfg model s

def distanceCertificate (cfg : Config) (model : Model cfg) :
    LawCertificate (totalProgram cfg).law (roundedLaw cfg model) where
  scale := 1
  slack := 1/2^128
  scale_nonneg := by norm_num
  slack_nonneg := by positivity
  sound := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,ENNReal.ofReal_one]
      using total_law_approximation cfg model

theorem source_law_approximation (cfg : Config) (model : Model cfg)
    (source : PMF (EntropyVector.Words 4)) (scale slack : ENNReal)
    (hSource : LawApproximation source (EntropyVector.seedProgram 4).law scale slack) :
    LawApproximation (source.map (totalOutput cfg)) (roundedLaw cfg model) scale
      (slack+scale*ENNReal.ofReal (1/2^128)) := by
  have h := hSource.map (totalOutput cfg)
  rw [← totalProgram_law] at h
  simpa only [mul_one] using h.trans (total_law_approximation cfg model)

end Stochastic.BoundedIEEESampler
