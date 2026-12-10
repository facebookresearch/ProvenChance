-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.LawApproxAbsolute
@[expose] public section
namespace Stochastic.LawApproximation
open MeasureTheory
open scoped ENNReal

theorem of_real_event_absolute {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {actual ideal : PMF α} (slack : ℝ) (nonnegative : 0≤slack)
    (bounded : ∀ event : Set α,|actual.toMeasure.real event-ideal.toMeasure.real event|≤slack) :
    LawApproximation actual ideal 1 (ENNReal.ofReal slack) := by
  constructor
  intro event
  rw [one_mul,← PMF.toMeasure_apply_eq_toOuterMeasure_apply actual (MeasurableSet.of_discrete),
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply ideal (MeasurableSet.of_discrete)]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal nonnegative]
  have h := bounded event
  rw [measureReal_def,measureReal_def] at h
  linarith [(abs_le.mp h).2]

end Stochastic.LawApproximation
