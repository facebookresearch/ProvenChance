-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.LocationScale.Accepted
public import Stochastic.Sampling.FullIEEE.Distance
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.LocationScaleQuantile
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def nativeOutput (family : Family) (parameters : Parameters) :
    EntropyVector.Words 4 → Option Float := FullIEEESampler.nativeOutput (config family parameters)

def totalOutput (family : Family) (parameters : Parameters) : EntropyVector.Words 4 → Float :=
  FullIEEESampler.totalOutput (config family parameters)

def totalProgram (family : Family) (parameters : Parameters) : Program Float :=
  FullIEEESampler.totalProgram (config family parameters)

def sampleFromSource (family : Family) (parameters : Parameters) : (USize → IO ByteArray) → IO Float :=
  FullIEEESampler.sampleFromSource (config family parameters)

def sample (family : Family) (parameters : Parameters) : IO Float :=
  FullIEEESampler.sample (config family parameters)

theorem totalOutput_no_nan (family : Family) (parameters : Parameters)
    (source : EntropyVector.Words 4) : (totalOutput family parameters source).isNaN = false :=
  FullIEEESampler.totalOutput_no_nan (config family parameters) source

theorem totalProgram_law (family : Family) (parameters : Parameters) :
    (totalProgram family parameters).law =
      (EntropyVector.seedProgram 4).law.map (totalOutput family parameters) :=
  FullIEEESampler.totalProgram_law (config family parameters)

theorem native_failure_two_pow128 (family : Family) (parameters : Parameters) :
    (FullIEEESampler.nativeProgram (config family parameters)).law.toMeasure {none} ≤
      ENNReal.ofReal (1/2^128) := FullIEEESampler.native_failure_two_pow128 (config family parameters)

theorem total_event_upper (family : Family) (parameters : Parameters) (s : Set Float) :
    (totalProgram family parameters).law.toMeasure s ≤
      ((measure family parameters).map (IEEEUniform.ieeeRounded .nearest)) s+ENNReal.ofReal (1/2^128) :=
  FullIEEESampler.total_event_upper (config family parameters) (model family parameters) s

theorem total_event_lower (family : Family) (parameters : Parameters) (s : Set Float) :
    ((measure family parameters).map (IEEEUniform.ieeeRounded .nearest)) s ≤
      (totalProgram family parameters).law.toMeasure s+ENNReal.ofReal (1/2^128) :=
  FullIEEESampler.total_event_lower (config family parameters) (model family parameters) s

noncomputable def roundedLaw (family : Family) (parameters : Parameters) : PMF Float :=
  FullIEEESampler.roundedLaw (config family parameters) (model family parameters)

theorem roundedLaw_toMeasure (family : Family) (parameters : Parameters) :
    (roundedLaw family parameters).toMeasure =
      (measure family parameters).map (IEEEUniform.ieeeRounded .nearest) :=
  FullIEEESampler.roundedLaw_toMeasure (config family parameters) (model family parameters)

theorem total_law_approximation (family : Family) (parameters : Parameters) :
    LawApproximation (totalProgram family parameters).law (roundedLaw family parameters) 1
      (ENNReal.ofReal (1/2^128)) :=
  FullIEEESampler.total_law_approximation (config family parameters) (model family parameters)

theorem rounded_law_approximation (family : Family) (parameters : Parameters) :
    LawApproximation (roundedLaw family parameters) (totalProgram family parameters).law 1
      (ENNReal.ofReal (1/2^128)) :=
  FullIEEESampler.rounded_law_approximation (config family parameters) (model family parameters)

def distanceCertificate (family : Family) (parameters : Parameters) :
    LawCertificate (totalProgram family parameters).law (roundedLaw family parameters) where
  scale := 1
  slack := 1/2^128
  scale_nonneg := by norm_num
  slack_nonneg := by positivity
  sound := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,ENNReal.ofReal_one]
      using total_law_approximation family parameters

theorem source_law_approximation (family : Family) (parameters : Parameters)
    (source : PMF (EntropyVector.Words 4)) (scale slack : ENNReal)
    (hSource : LawApproximation source (EntropyVector.seedProgram 4).law scale slack) :
    LawApproximation (source.map (totalOutput family parameters)) (roundedLaw family parameters) scale
      (slack+scale*ENNReal.ofReal (1/2^128)) :=
  FullIEEESampler.source_law_approximation (config family parameters) (model family parameters)
    source scale slack hSource

theorem gaussian_event_upper (parameters : Parameters) (s : Set Float) :
    (totalProgram .gaussian parameters).law.toMeasure s ≤
      ((gaussianReal parameters.location
        ⟨(parameters.scale.value : ℝ)^2,sq_nonneg (parameters.scale.value : ℝ)⟩).map
        (IEEEUniform.ieeeRounded .nearest)) s+ENNReal.ofReal (1/2^128) := by
  simpa only [gaussian_measure] using total_event_upper .gaussian parameters s

theorem gaussian_event_lower (parameters : Parameters) (s : Set Float) :
    ((gaussianReal parameters.location
      ⟨(parameters.scale.value : ℝ)^2,sq_nonneg (parameters.scale.value : ℝ)⟩).map
      (IEEEUniform.ieeeRounded .nearest)) s ≤
        (totalProgram .gaussian parameters).law.toMeasure s+ENNReal.ofReal (1/2^128) := by
  simpa only [gaussian_measure] using total_event_lower .gaussian parameters s

end Stochastic.LocationScaleQuantile
