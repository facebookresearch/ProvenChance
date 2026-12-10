-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CDFCompiler
public import Stochastic.Sampling.Exponential.RateSampler
public import Stochastic.Sampling.LocationScale.Sampler
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.MonotoneCDFInstances
open MeasureTheory ProbabilityTheory PartialCDFSearch MonotoneCDFCompiler
open scoped ENNReal

noncomputable def exponentialLaw (rate : PositiveParameter) : Law :=
  let hr : (0 : ℝ) < rate.value := by exact_mod_cast rate.positive
  let _ : Fact ((0 : ℝ) < rate.value) := ⟨hr⟩
  { source := Probability.ofMeasure (expMeasure rate.value)
    cdf := ExponentialRateCDF.actual rate.value
    measurable := ExponentialRateCDF.actual_measurable rate.value
    monotone := by
      intro x y h
      rw [← ExponentialRateCDF.actual_measure rate.value hr x,
        ← ExponentialRateCDF.actual_measure rate.value hr y]
      exact monotone_cdf (expMeasure rate.value) h
    uniform_law := ExponentialRateCDF.actual_uniform_law rate.value hr }

theorem exponential_certificate (rate : PositiveParameter) :
    Certificate (ExponentialRateQuantile.config rate) (exponentialLaw rate) := by
  constructor
  intro j hj hc
  change ((ExponentialRateQuantile.bounds rate j).lower : ℝ) ≤
    ExponentialRateCDF.actual rate.value (Numeric.IEEEFullGrid.boundary j) ∧
      ExponentialRateCDF.actual rate.value (Numeric.IEEEFullGrid.boundary j) ≤
        ((ExponentialRateQuantile.bounds rate j).upper : ℝ)
  have h := ExponentialRateQuantile.raw_bounds_sound rate (Numeric.IEEEFullGrid.boundary j)
  simpa only [ExponentialRateQuantile.bounds,Nat.ne_of_gt hj,not_le.mpr hc,↓reduceIte] using h

noncomputable def locationScaleLaw (family : LocationScaleQuantile.Family)
    (parameters : LocationScaleQuantile.Parameters) : Law where
  source := Probability.ofMeasure (LocationScaleQuantile.measure family parameters)
  cdf := LocationScaleQuantile.cdf family parameters
  measurable := LocationScaleQuantile.cdf_measurable family parameters
  monotone := (LocationScaleQuantile.cdf_strictMono family parameters).monotone
  uniform_law := LocationScaleQuantile.uniform_law family parameters

theorem locationScale_certificate (family : LocationScaleQuantile.Family)
    (parameters : LocationScaleQuantile.Parameters) :
    Certificate (LocationScaleQuantile.config family parameters) (locationScaleLaw family parameters) := by
  constructor
  intro j hj hc
  change ((LocationScaleQuantile.bounds family parameters j).lower : ℝ) ≤
    LocationScaleQuantile.cdf family parameters (Numeric.IEEEFullGrid.boundary j) ∧
      LocationScaleQuantile.cdf family parameters (Numeric.IEEEFullGrid.boundary j) ≤
        ((LocationScaleQuantile.bounds family parameters j).upper : ℝ)
  have h := LocationScaleQuantile.point_bounds_sound family parameters (Numeric.IEEEFullGrid.boundary j)
  simpa only [LocationScaleQuantile.bounds,Nat.ne_of_gt hj,not_le.mpr hc,↓reduceIte] using h

theorem exponential_native (rate : PositiveParameter) :
    native (ExponentialRateQuantile.config rate) = ExponentialRateQuantile.totalOutput rate := rfl

theorem locationScale_native (family : LocationScaleQuantile.Family)
    (parameters : LocationScaleQuantile.Parameters) :
    native (LocationScaleQuantile.config family parameters) =
      LocationScaleQuantile.totalOutput family parameters := rfl

theorem exponential_event_upper (rate : PositiveParameter) (s : Set Float) :
    (ExponentialRateQuantile.totalProgram rate).law.toMeasure s ≤
      ((expMeasure rate.value).map (IEEEUniform.ieeeRounded .nearest)) s+
        ENNReal.ofReal (1/2^128) :=
  event_upper (ExponentialRateQuantile.config rate) (exponentialLaw rate)
    (exponential_certificate rate) s

theorem exponential_event_lower (rate : PositiveParameter) (s : Set Float) :
    ((expMeasure rate.value).map (IEEEUniform.ieeeRounded .nearest)) s ≤
      (ExponentialRateQuantile.totalProgram rate).law.toMeasure s+ENNReal.ofReal (1/2^128) :=
  event_lower (ExponentialRateQuantile.config rate) (exponentialLaw rate)
    (exponential_certificate rate) s

theorem locationScale_event_upper (family : LocationScaleQuantile.Family)
    (parameters : LocationScaleQuantile.Parameters) (s : Set Float) :
    (LocationScaleQuantile.totalProgram family parameters).law.toMeasure s ≤
      ((LocationScaleQuantile.measure family parameters).map (IEEEUniform.ieeeRounded .nearest)) s+
        ENNReal.ofReal (1/2^128) :=
  event_upper (LocationScaleQuantile.config family parameters) (locationScaleLaw family parameters)
    (locationScale_certificate family parameters) s

theorem locationScale_event_lower (family : LocationScaleQuantile.Family)
    (parameters : LocationScaleQuantile.Parameters) (s : Set Float) :
    ((LocationScaleQuantile.measure family parameters).map (IEEEUniform.ieeeRounded .nearest)) s ≤
      (LocationScaleQuantile.totalProgram family parameters).law.toMeasure s+
        ENNReal.ofReal (1/2^128) :=
  event_lower (LocationScaleQuantile.config family parameters) (locationScaleLaw family parameters)
    (locationScale_certificate family parameters) s

end Stochastic.MonotoneCDFInstances
