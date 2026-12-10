-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.RealOrderEvents
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
namespace Stochastic.ProductOrderTransport
open Set MeasureTheory
open scoped ENNReal

theorem real_product {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (first : Measure α) (second : Measure β) [IsProbabilityMeasure first] [IsProbabilityMeasure second]
    (event : Set (α × β)) (measurable : MeasurableSet event) :
    (first.prod second).real event=∫ x,second.real (Prod.mk x ⁻¹' event) ∂first := by
  unfold Measure.real
  rw [Measure.prod_apply measurable]
  exact (integral_toReal (measurable_measure_prodMk_left measurable).aemeasurable
    (Filter.Eventually.of_forall (fun _ => measure_lt_top second _))).symm

theorem integral_difference {α : Type*} [MeasurableSpace α] (measure : Measure α)
    [IsProbabilityMeasure measure] (f g : α → ℝ) (hf : Integrable f measure) (hg : Integrable g measure)
    (error : ℝ) (bound : ∀ x,|f x-g x|≤error) :
    |(∫ x,f x ∂measure)-(∫ x,g x ∂measure)|≤error := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := measure) (f := fun x => f x-g x)
    (Filter.Eventually.of_forall (fun x => show ‖f x-g x‖≤error by simpa only [Real.norm_eq_abs] using bound x))
  simpa only [probReal_univ,mul_one] using h

/-- Replacing one independent coordinate costs its open/closed CDF defect,
for an event whose sections are monotone. The other distribution is arbitrary. -/
theorem single_coordinate {β : Type*} [MeasurableSpace β] (others : Measure β)
    (actual ideal : Measure ℝ) [IsProbabilityMeasure others] [IsProbabilityMeasure actual]
    [IsProbabilityMeasure ideal] (error : ℝ) (nonnegative : 0≤error)
    (closed : ∀ t,|actual.real (Iic t)-ideal.real (Iic t)|≤error)
    (opened : ∀ t,|actual.real (Iio t)-ideal.real (Iio t)|≤error)
    (event : Set (β × ℝ)) (measurable : MeasurableSet event)
    (monotone_sections : ∀ othersValue,
      IsLowerSet (Prod.mk othersValue ⁻¹' event) ∨ IsUpperSet (Prod.mk othersValue ⁻¹' event)) :
    |(others.prod actual).real event-(others.prod ideal).real event|≤error := by
  rw [real_product others actual event measurable,real_product others ideal event measurable]
  apply integral_difference others _ _
    (Measure.integrable_measure_prodMk_left measurable (measure_ne_top _ _))
    (Measure.integrable_measure_prodMk_left measurable (measure_ne_top _ _)) error
  intro value
  obtain lower | upper := monotone_sections value
  · exact RealOrderEvents.lower_probability_bound actual ideal error nonnegative closed opened _ lower
  · exact RealOrderEvents.upper_probability_bound actual ideal error nonnegative closed opened _ upper

end Stochastic.ProductOrderTransport
