-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.RealOrderEvents
@[expose] public section
namespace Stochastic.BoundedCDFTransport
open Set MeasureTheory

theorem event_mono {Ω : Type*} [MeasurableSpace Ω] (source : Measure Ω)
    [IsProbabilityMeasure source] (left right : Set Ω) (subset : left≤ᵐ[source] right) :
    source.real left≤source.real right :=
  ENNReal.toReal_mono (measure_ne_top source right) (measure_mono_ae subset)

/-- Bounded rounding error and a bound on ideal CDF increments give an
explicit CDF guarantee for executable transformations. The machine law
may have atoms; both strict and non-strict thresholds are supported. -/
theorem closed {Ω : Type*} [MeasurableSpace Ω] (source : Measure Ω)
    [IsProbabilityMeasure source] (actual ideal : Ω → ℝ)
    (actual_measurable : Measurable actual) (ideal_measurable : Measurable ideal)
    (radius error : ℝ) (bounded : ∀ᵐ x ∂source,|actual x-ideal x|≤radius)
    (increments : ∀ t,
      (source.map ideal).real (Iic (t+radius))-(source.map ideal).real (Iic t)≤error ∧
      (source.map ideal).real (Iic t)-(source.map ideal).real (Iic (t-radius))≤error)
    (threshold : ℝ) :
    |(source.map actual).real (Iic threshold)-(source.map ideal).real (Iic threshold)|≤error := by
  have above : (source.map actual).real (Iic threshold)≤
      (source.map ideal).real (Iic (threshold+radius)) := by
    rw [map_measureReal_apply actual_measurable measurableSet_Iic,
      map_measureReal_apply ideal_measurable measurableSet_Iic]
    apply event_mono
    filter_upwards [bounded] with x bound
    intro inside
    change actual x≤threshold at inside
    change ideal x≤threshold+radius
    linarith [(abs_le.mp bound).1]
  have below : (source.map ideal).real (Iic (threshold-radius))≤
      (source.map actual).real (Iic threshold) := by
    rw [map_measureReal_apply actual_measurable measurableSet_Iic,
      map_measureReal_apply ideal_measurable measurableSet_Iic]
    apply event_mono
    filter_upwards [bounded] with x bound
    intro inside
    change ideal x≤threshold-radius at inside
    change actual x≤threshold
    linarith [(abs_le.mp bound).2]
  exact abs_le.mpr ⟨by linarith [(increments threshold).2],by linarith [(increments threshold).1]⟩

theorem opened {Ω : Type*} [MeasurableSpace Ω] (source : Measure Ω)
    [IsProbabilityMeasure source] (actual ideal : Ω → ℝ)
    (actual_measurable : Measurable actual) (ideal_measurable : Measurable ideal)
    (radius error : ℝ) (bounded : ∀ᵐ x ∂source,|actual x-ideal x|≤radius)
    (increments : ∀ t,
      (source.map ideal).real (Iio (t+radius))-(source.map ideal).real (Iio t)≤error ∧
      (source.map ideal).real (Iio t)-(source.map ideal).real (Iio (t-radius))≤error)
    (threshold : ℝ) :
    |(source.map actual).real (Iio threshold)-(source.map ideal).real (Iio threshold)|≤error := by
  have above : (source.map actual).real (Iio threshold)≤
      (source.map ideal).real (Iio (threshold+radius)) := by
    rw [map_measureReal_apply actual_measurable measurableSet_Iio,
      map_measureReal_apply ideal_measurable measurableSet_Iio]
    apply event_mono
    filter_upwards [bounded] with x bound
    intro inside
    change actual x<threshold at inside
    change ideal x<threshold+radius
    linarith [(abs_le.mp bound).1]
  have below : (source.map ideal).real (Iio (threshold-radius))≤
      (source.map actual).real (Iio threshold) := by
    rw [map_measureReal_apply actual_measurable measurableSet_Iio,
      map_measureReal_apply ideal_measurable measurableSet_Iio]
    apply event_mono
    filter_upwards [bounded] with x bound
    intro inside
    change ideal x<threshold-radius at inside
    change actual x<threshold
    linarith [(abs_le.mp bound).2]
  exact abs_le.mpr ⟨by linarith [(increments threshold).2],by linarith [(increments threshold).1]⟩

end Stochastic.BoundedCDFTransport
