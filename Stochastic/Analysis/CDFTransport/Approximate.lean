-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.CDFTransport.Basic
@[expose] public section
namespace Stochastic.BoundedCDFTransport
open Set MeasureTheory

theorem closed_approximate {Ω : Type*} [MeasurableSpace Ω] (source : Measure Ω)
    [IsProbabilityMeasure source] (actual reference : Ω → ℝ) (ideal : Measure ℝ)
    (actual_measurable : Measurable actual) (reference_measurable : Measurable reference)
    (radius grid : ℝ) (bounded : ∀ᵐ x ∂source,|actual x-reference x|≤radius)
    (grid_bound : ∀ t,|(source.map reference).real (Iic t)-ideal.real (Iic t)|≤grid)
    (increments : ∀ t,
      ideal.real (Iic (t+radius))-ideal.real (Iic t)≤radius ∧
      ideal.real (Iic t)-ideal.real (Iic (t-radius))≤radius)
    (threshold : ℝ) :
    |(source.map actual).real (Iic threshold)-ideal.real (Iic threshold)|≤radius+grid := by
  have above : (source.map actual).real (Iic threshold)≤
      (source.map reference).real (Iic (threshold+radius)) := by
    rw [map_measureReal_apply actual_measurable measurableSet_Iic,
      map_measureReal_apply reference_measurable measurableSet_Iic]
    apply event_mono
    filter_upwards [bounded] with x bound
    intro inside
    change actual x≤threshold at inside
    change reference x≤threshold+radius
    linarith [(abs_le.mp bound).1]
  have below : (source.map reference).real (Iic (threshold-radius))≤
      (source.map actual).real (Iic threshold) := by
    rw [map_measureReal_apply actual_measurable measurableSet_Iic,
      map_measureReal_apply reference_measurable measurableSet_Iic]
    apply event_mono
    filter_upwards [bounded] with x bound
    intro inside
    change reference x≤threshold-radius at inside
    change actual x≤threshold
    linarith [(abs_le.mp bound).2]
  exact abs_le.mpr ⟨by linarith [(increments threshold).2,(abs_le.mp (grid_bound (threshold-radius))).1],
    by linarith [(increments threshold).1,(abs_le.mp (grid_bound (threshold+radius))).2]⟩

theorem open_approximate {Ω : Type*} [MeasurableSpace Ω] (source : Measure Ω)
    [IsProbabilityMeasure source] (actual reference : Ω → ℝ) (ideal : Measure ℝ)
    (actual_measurable : Measurable actual) (reference_measurable : Measurable reference)
    (radius grid : ℝ) (bounded : ∀ᵐ x ∂source,|actual x-reference x|≤radius)
    (grid_bound : ∀ t,|(source.map reference).real (Iio t)-ideal.real (Iio t)|≤grid)
    (increments : ∀ t,
      ideal.real (Iio (t+radius))-ideal.real (Iio t)≤radius ∧
      ideal.real (Iio t)-ideal.real (Iio (t-radius))≤radius)
    (threshold : ℝ) :
    |(source.map actual).real (Iio threshold)-ideal.real (Iio threshold)|≤radius+grid := by
  have above : (source.map actual).real (Iio threshold)≤
      (source.map reference).real (Iio (threshold+radius)) := by
    rw [map_measureReal_apply actual_measurable measurableSet_Iio,
      map_measureReal_apply reference_measurable measurableSet_Iio]
    apply event_mono
    filter_upwards [bounded] with x bound
    intro inside
    change actual x<threshold at inside
    change reference x<threshold+radius
    linarith [(abs_le.mp bound).1]
  have below : (source.map reference).real (Iio (threshold-radius))≤
      (source.map actual).real (Iio threshold) := by
    rw [map_measureReal_apply actual_measurable measurableSet_Iio,
      map_measureReal_apply reference_measurable measurableSet_Iio]
    apply event_mono
    filter_upwards [bounded] with x bound
    intro inside
    change reference x<threshold-radius at inside
    change actual x<threshold
    linarith [(abs_le.mp bound).2]
  exact abs_le.mpr ⟨by linarith [(increments threshold).2,(abs_le.mp (grid_bound (threshold-radius))).1],
    by linarith [(increments threshold).1,(abs_le.mp (grid_bound (threshold+radius))).2]⟩

end Stochastic.BoundedCDFTransport
