-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.Approximation
@[expose] public section

namespace Stochastic.LawApproximation
open MeasureTheory
open scoped ENNReal

/-- An all-event finite law defect transfers to real event probabilities
without losing its sign or adding a cardinality factor. -/
theorem real_event_bound {α : Type*} [MeasurableSpace α] {actual ideal : PMF α}
    (slack : ℝ) (nonnegative : 0≤slack)
    (h : LawApproximation actual ideal 1 (ENNReal.ofReal slack))
    (event : Set α) (measurable : MeasurableSet event) :
    actual.toMeasure.real event≤ ideal.toMeasure.real event+slack := by
  have bound := h.event_bound event
  rw [one_mul,← PMF.toMeasure_apply_eq_toOuterMeasure_apply actual measurable,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply ideal measurable] at bound
  have finite : ideal.toMeasure event+ENNReal.ofReal slack≠∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩
  have real_bound := ENNReal.toReal_mono finite bound
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal nonnegative] at real_bound
  exact real_bound

end Stochastic.LawApproximation
