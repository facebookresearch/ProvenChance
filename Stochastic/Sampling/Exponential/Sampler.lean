-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.Accepted
public import Stochastic.Sampling.BoundedIEEE.Distance
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ExponentialQuantile
open MeasureTheory ProbabilityTheory
open scoped ENNReal

def nativeOutput : EntropyVector.Words 4 → Option Float :=
  BoundedIEEESampler.nativeOutput config

def totalOutput : EntropyVector.Words 4 → Float := BoundedIEEESampler.totalOutput config
def totalProgram : Program Float := BoundedIEEESampler.totalProgram config
def sampleFromSource : (USize → IO ByteArray) → IO Float := BoundedIEEESampler.sampleFromSource config
def sample : IO Float := BoundedIEEESampler.sample config

theorem totalOutput_finite (source : EntropyVector.Words 4) : (totalOutput source).isFinite = true :=
  BoundedIEEESampler.totalOutput_finite config source

theorem totalProgram_law : totalProgram.law = (EntropyVector.seedProgram 4).law.map totalOutput :=
  BoundedIEEESampler.totalProgram_law config

theorem native_failure_two_pow128 :
    (BoundedIEEESampler.nativeProgram config).law.toMeasure {none} ≤ ENNReal.ofReal (1/2^128) :=
  BoundedIEEESampler.native_failure_two_pow128 config

theorem total_event_upper (s : Set Float) : totalProgram.law.toMeasure s ≤
    ((expMeasure 1).map (IEEEUniform.ieeeRounded .nearest)) s+ENNReal.ofReal (1/2^128) :=
  BoundedIEEESampler.total_event_upper config model s

theorem total_event_lower (s : Set Float) :
    ((expMeasure 1).map (IEEEUniform.ieeeRounded .nearest)) s ≤
      totalProgram.law.toMeasure s+ENNReal.ofReal (1/2^128) :=
  BoundedIEEESampler.total_event_lower config model s

noncomputable def roundedLaw : PMF Float := BoundedIEEESampler.roundedLaw config model

theorem roundedLaw_toMeasure : roundedLaw.toMeasure =
    (expMeasure 1).map (IEEEUniform.ieeeRounded .nearest) :=
  BoundedIEEESampler.roundedLaw_toMeasure config model

theorem total_law_approximation :
    LawApproximation totalProgram.law roundedLaw 1 (ENNReal.ofReal (1/2^128)) :=
  BoundedIEEESampler.total_law_approximation config model

theorem rounded_law_approximation :
    LawApproximation roundedLaw totalProgram.law 1 (ENNReal.ofReal (1/2^128)) :=
  BoundedIEEESampler.rounded_law_approximation config model

def distanceCertificate : LawCertificate totalProgram.law roundedLaw where
  scale := 1
  slack := 1/2^128
  scale_nonneg := by norm_num
  slack_nonneg := by positivity
  sound := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,ENNReal.ofReal_one]
      using total_law_approximation

theorem source_law_approximation (source : PMF (EntropyVector.Words 4)) (scale slack : ENNReal)
    (hSource : LawApproximation source (EntropyVector.seedProgram 4).law scale slack) :
    LawApproximation (source.map totalOutput) roundedLaw scale
      (slack+scale*ENNReal.ofReal (1/2^128)) :=
  BoundedIEEESampler.source_law_approximation config model source scale slack hSource

end Stochastic.ExponentialQuantile
