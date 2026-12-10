-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.RateSampler
public import Stochastic.Sampling.LocationScale.Sampler
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ContinuousSampling
open scoped ENNReal

/-- Executable parameters determine both the sampler and its actual rounded
continuous law. Real probability values are absent from this datatype. -/
inductive Distribution where
  | exponential (rate : PositiveParameter)
  | gaussian (parameters : LocationScaleQuantile.Parameters)
  | laplace (parameters : LocationScaleQuantile.Parameters)

def Distribution.native : Distribution → EntropyVector.Words 4 → Float
  | .exponential rate => ExponentialRateQuantile.totalOutput rate
  | .gaussian parameters => LocationScaleQuantile.totalOutput .gaussian parameters
  | .laplace parameters => LocationScaleQuantile.totalOutput .laplace parameters

def Distribution.program : Distribution → Program Float
  | .exponential rate => ExponentialRateQuantile.totalProgram rate
  | .gaussian parameters => LocationScaleQuantile.totalProgram .gaussian parameters
  | .laplace parameters => LocationScaleQuantile.totalProgram .laplace parameters

def Distribution.sampleFromSource : Distribution → (USize → IO ByteArray) → IO Float
  | .exponential rate => ExponentialRateQuantile.sampleFromSource rate
  | .gaussian parameters => LocationScaleQuantile.sampleFromSource .gaussian parameters
  | .laplace parameters => LocationScaleQuantile.sampleFromSource .laplace parameters

theorem Distribution.sampleFromSource_eq_native (distribution : Distribution)
    (readBytes : USize → IO ByteArray) :
    distribution.sampleFromSource readBytes =
      (do return distribution.native (← EntropyVector.fromSource readBytes 4)) := by
  cases distribution <;> rfl

noncomputable def Distribution.idealLaw : Distribution → PMF Float
  | .exponential rate => ExponentialRateQuantile.roundedLaw rate
  | .gaussian parameters => LocationScaleQuantile.roundedLaw .gaussian parameters
  | .laplace parameters => LocationScaleQuantile.roundedLaw .laplace parameters

theorem Distribution.program_law (distribution : Distribution) :
    distribution.program.law = (EntropyVector.seedProgram 4).law.map distribution.native := by
  cases distribution with
  | exponential rate => exact ExponentialRateQuantile.totalProgram_law rate
  | gaussian parameters => exact LocationScaleQuantile.totalProgram_law .gaussian parameters
  | laplace parameters => exact LocationScaleQuantile.totalProgram_law .laplace parameters

theorem Distribution.native_no_nan (distribution : Distribution) (words : EntropyVector.Words 4) :
    (distribution.native words).isNaN = false := by
  cases distribution with
  | exponential rate => exact ExponentialRateQuantile.totalOutput_no_nan rate words
  | gaussian parameters => exact LocationScaleQuantile.totalOutput_no_nan .gaussian parameters words
  | laplace parameters => exact LocationScaleQuantile.totalOutput_no_nan .laplace parameters words

theorem Distribution.law_approximation (distribution : Distribution) :
    LawApproximation distribution.program.law distribution.idealLaw 1 (ENNReal.ofReal (1/2^128)) := by
  cases distribution with
  | exponential rate => exact ExponentialRateQuantile.total_law_approximation rate
  | gaussian parameters => exact LocationScaleQuantile.total_law_approximation .gaussian parameters
  | laplace parameters => exact LocationScaleQuantile.total_law_approximation .laplace parameters

theorem Distribution.reverse_law_approximation (distribution : Distribution) :
    LawApproximation distribution.idealLaw distribution.program.law 1 (ENNReal.ofReal (1/2^128)) := by
  cases distribution with
  | exponential rate => exact ExponentialRateQuantile.rounded_law_approximation rate
  | gaussian parameters => exact LocationScaleQuantile.rounded_law_approximation .gaussian parameters
  | laplace parameters => exact LocationScaleQuantile.rounded_law_approximation .laplace parameters

end Stochastic.ContinuousSampling
