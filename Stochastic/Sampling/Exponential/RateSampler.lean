-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.RateAccepted
public import Stochastic.Sampling.FullIEEE.Distance
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ExponentialRateQuantile
open MeasureTheory ProbabilityTheory
open scoped ENNReal

def nativeOutput (rate : PositiveParameter) : EntropyVector.Words 4 → Option Float :=
  FullIEEESampler.nativeOutput (config rate)

def totalOutput (rate : PositiveParameter) : EntropyVector.Words 4 → Float :=
  FullIEEESampler.totalOutput (config rate)

def totalProgram (rate : PositiveParameter) : Program Float :=
  FullIEEESampler.totalProgram (config rate)

def sampleFromSource (rate : PositiveParameter) : (USize → IO ByteArray) → IO Float :=
  FullIEEESampler.sampleFromSource (config rate)

def sample (rate : PositiveParameter) : IO Float := FullIEEESampler.sample (config rate)

theorem totalOutput_no_nan (rate : PositiveParameter) (source : EntropyVector.Words 4) :
    (totalOutput rate source).isNaN = false := FullIEEESampler.totalOutput_no_nan (config rate) source

theorem totalProgram_law (rate : PositiveParameter) :
    (totalProgram rate).law = (EntropyVector.seedProgram 4).law.map (totalOutput rate) :=
  FullIEEESampler.totalProgram_law (config rate)

theorem native_failure_two_pow128 (rate : PositiveParameter) :
    (FullIEEESampler.nativeProgram (config rate)).law.toMeasure {none} ≤ ENNReal.ofReal (1/2^128) :=
  FullIEEESampler.native_failure_two_pow128 (config rate)

theorem total_event_upper (rate : PositiveParameter) (s : Set Float) :
    (totalProgram rate).law.toMeasure s ≤
      ((expMeasure rate.value).map (IEEEUniform.ieeeRounded .nearest)) s+ENNReal.ofReal (1/2^128) :=
  FullIEEESampler.total_event_upper (config rate) (model rate) s

theorem total_event_lower (rate : PositiveParameter) (s : Set Float) :
    ((expMeasure rate.value).map (IEEEUniform.ieeeRounded .nearest)) s ≤
      (totalProgram rate).law.toMeasure s+ENNReal.ofReal (1/2^128) :=
  FullIEEESampler.total_event_lower (config rate) (model rate) s

noncomputable def roundedLaw (rate : PositiveParameter) : PMF Float :=
  FullIEEESampler.roundedLaw (config rate) (model rate)

theorem roundedLaw_toMeasure (rate : PositiveParameter) :
    (roundedLaw rate).toMeasure = (expMeasure rate.value).map (IEEEUniform.ieeeRounded .nearest) :=
  FullIEEESampler.roundedLaw_toMeasure (config rate) (model rate)

theorem total_law_approximation (rate : PositiveParameter) :
    LawApproximation (totalProgram rate).law (roundedLaw rate) 1 (ENNReal.ofReal (1/2^128)) :=
  FullIEEESampler.total_law_approximation (config rate) (model rate)

theorem rounded_law_approximation (rate : PositiveParameter) :
    LawApproximation (roundedLaw rate) (totalProgram rate).law 1 (ENNReal.ofReal (1/2^128)) :=
  FullIEEESampler.rounded_law_approximation (config rate) (model rate)

def distanceCertificate (rate : PositiveParameter) :
    LawCertificate (totalProgram rate).law (roundedLaw rate) where
  scale := 1
  slack := 1/2^128
  scale_nonneg := by norm_num
  slack_nonneg := by positivity
  sound := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,ENNReal.ofReal_one]
      using total_law_approximation rate

theorem source_law_approximation (rate : PositiveParameter)
    (source : PMF (EntropyVector.Words 4)) (scale slack : ENNReal)
    (hSource : LawApproximation source (EntropyVector.seedProgram 4).law scale slack) :
    LawApproximation (source.map (totalOutput rate)) (roundedLaw rate) scale
      (slack+scale*ENNReal.ofReal (1/2^128)) :=
  FullIEEESampler.source_law_approximation (config rate) (model rate) source scale slack hSource

end Stochastic.ExponentialRateQuantile
