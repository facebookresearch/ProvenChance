-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.LawApproxReal
@[expose] public section
namespace Stochastic.LawApproximation
open Set MeasureTheory
open scoped ENNReal

/-- For probability laws, an all-event one-sided additive defect also
bounds the absolute event-probability error, by applying it to the complement. -/
theorem real_event_absolute {α : Type*} [MeasurableSpace α] {actual ideal : PMF α}
    (slack : ℝ) (nonnegative : 0≤slack)
    (h : LawApproximation actual ideal 1 (ENNReal.ofReal slack))
    (event : Set α) (measurable : MeasurableSet event) :
    |actual.toMeasure.real event-ideal.toMeasure.real event|≤slack := by
  have above := real_event_bound slack nonnegative h event measurable
  have below := real_event_bound slack nonnegative h eventᶜ measurable.compl
  rw [measureReal_compl measurable,measureReal_compl measurable,probReal_univ,probReal_univ] at below
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Stochastic.LawApproximation
