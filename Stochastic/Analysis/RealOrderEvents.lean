-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
@[expose] public section
namespace Stochastic.RealOrderEvents
open Set MeasureTheory

/-- Every lower event is an open or closed threshold, or is trivial.
The closed case is retained explicitly to account for machine-value ties. -/
theorem lower_classification (event : Set ℝ) (lower : IsLowerSet event) :
    event=∅ ∨ event=univ ∨ ∃ threshold, event=Iic threshold ∨ event=Iio threshold := by
  classical
  by_cases empty : event=∅
  · exact Or.inl empty
  have nonempty : event.Nonempty := Set.nonempty_iff_ne_empty.mpr empty
  by_cases bounded : BddAbove event
  · right; right
    refine ⟨sSup event,?_⟩
    by_cases endpoint : sSup event∈event
    · left
      ext x
      exact ⟨fun member => le_csSup bounded member,fun member => lower member endpoint⟩
    · right
      ext x
      constructor
      · intro member
        exact lt_of_le_of_ne (le_csSup bounded member) (fun same => endpoint (same ▸ member))
      · intro inside
        obtain ⟨y,member,greater⟩ := (lt_csSup_iff bounded nonempty).mp inside
        exact lower greater.le member
  · right; left
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,member,greater⟩ := not_bddAbove_iff.mp bounded x
    exact lower greater.le member

theorem measurable_lower (event : Set ℝ) (lower : IsLowerSet event) : MeasurableSet event := by
  obtain empty | whole | ⟨t,closed | opened⟩ := lower_classification event lower
  · exact empty ▸ MeasurableSet.empty
  · exact whole ▸ MeasurableSet.univ
  · exact closed ▸ measurableSet_Iic
  · exact opened ▸ measurableSet_Iio

theorem measurable_upper (event : Set ℝ) (upper : IsUpperSet event) : MeasurableSet event := by
  have h := (measurable_lower eventᶜ upper.compl).compl
  simpa only [compl_compl] using h

/-- Both open and closed CDF comparisons suffice for every monotone event;
no continuity of the machine-valued distribution is needed. -/
theorem lower_probability_bound (actual ideal : Measure ℝ) [IsProbabilityMeasure actual]
    [IsProbabilityMeasure ideal] (error : ℝ) (nonnegative : 0≤error)
    (closed : ∀ t,|actual.real (Iic t)-ideal.real (Iic t)|≤error)
    (opened : ∀ t,|actual.real (Iio t)-ideal.real (Iio t)|≤error)
    (event : Set ℝ) (lower : IsLowerSet event) :
    |actual.real event-ideal.real event|≤error := by
  obtain empty | whole | ⟨t,is_closed | is_opened⟩ := lower_classification event lower
  · simpa only [empty,measureReal_empty,sub_self,abs_zero] using nonnegative
  · simpa only [whole,probReal_univ,sub_self,abs_zero] using nonnegative
  · exact is_closed ▸ closed t
  · exact is_opened ▸ opened t

theorem upper_probability_bound (actual ideal : Measure ℝ) [IsProbabilityMeasure actual]
    [IsProbabilityMeasure ideal] (error : ℝ) (nonnegative : 0≤error)
    (closed : ∀ t,|actual.real (Iic t)-ideal.real (Iic t)|≤error)
    (opened : ∀ t,|actual.real (Iio t)-ideal.real (Iio t)|≤error)
    (event : Set ℝ) (upper : IsUpperSet event) :
    |actual.real event-ideal.real event|≤error := by
  have h := lower_probability_bound actual ideal error nonnegative closed opened eventᶜ upper.compl
  rw [measureReal_compl (measurable_upper event upper),measureReal_compl (measurable_upper event upper)] at h
  simpa only [probReal_univ,sub_sub_sub_cancel_left,abs_sub_comm] using h

end Stochastic.RealOrderEvents
