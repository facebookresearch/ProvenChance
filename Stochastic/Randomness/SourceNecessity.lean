-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.SeedLaw

@[expose] public section

/-! A source-free statistical bound below one is possible precisely when
the algorithm has no failing seed. This makes the necessary source condition
a mathematical theorem rather than an undocumented implementation premise. -/

namespace Stochastic.Randomness.SourceNecessity

open MeasureTheory
open scoped ENNReal

variable {Seed : Type*} [MeasurableSpace Seed]

theorem universal_bound_iff (bad : Set Seed) (hbad : MeasurableSet bad)
    (delta : ℝ≥0∞) (hdelta : delta < 1) :
    (∀ source : Measure Seed, IsProbabilityMeasure source → source bad ≤ delta) ↔
      bad = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro seed hseed
    have hbound := h (Measure.dirac seed) inferInstance
    rw [Measure.dirac_apply' seed hbad, Set.indicator_of_mem hseed] at hbound
    exact (not_le_of_gt hdelta) hbound
  · intro h source _
    simp [h]

theorem failing_seed_forces_unit_slack (bad : Set Seed) (hbad : MeasurableSet bad)
    (seed : Seed) (hseed : seed ∈ bad) (delta : ℝ≥0∞)
    (hbound : ∀ source : Measure Seed, IsProbabilityMeasure source → source bad ≤ delta) :
    1 ≤ delta := by
  have h := hbound (Measure.dirac seed) inferInstance
  simpa only [Measure.dirac_apply' seed hbad, Set.indicator_of_mem hseed, Pi.one_apply] using h

end Stochastic.Randomness.SourceNecessity
