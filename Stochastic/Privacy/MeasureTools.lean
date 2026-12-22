-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
@[expose] public section

namespace Stochastic.Privacy
open MeasureTheory
open scoped ENNReal

/-- Transport a density through a measure-preserving measurable equivalence.
The density on the target is evaluated at the inverse image. -/
theorem map_density_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (ν : Measure β)
    (preserves : MeasurePreserving e μ ν) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,
    withDensity_apply f (hs.preimage e.measurable), withDensity_apply _ hs,
    ← preserves.map_eq]
  have transport := setLIntegral_map (μ := μ) (g := (e : α → β))
    (f := fun y => f (e.symm y)) hs (hf.comp e.symm.measurable) e.measurable
  simpa only [e.symm_apply_apply] using transport.symm

/-- A measurable postprocessor preserves an eventwise multiplicative and
additive privacy bound. The theorem also applies to non-finite output spaces. -/
theorem postprocess {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (scale slack : ℝ≥0∞)
    (bound : ∀ s, MeasurableSet s → μ s ≤ scale * ν s + slack)
    (f : α → β) (hf : Measurable f) (s : Set β) (hs : MeasurableSet s) :
    μ.map f s ≤ scale * ν.map f s + slack := by
  rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
  exact bound _ (hs.preimage hf)

/-- Approximation on both neighbouring inputs costs one error term on the
left and one multiplied by the privacy scale on the right. -/
theorem approximate_event (p q idealP idealQ scale leftError rightError slack : ℝ≥0∞)
    (left : p ≤ idealP + leftError)
    (privacy : idealP ≤ scale * idealQ + slack)
    (right : idealQ ≤ q + rightError) :
    p ≤ scale * q + (slack + leftError + scale * rightError) := by
  calc
    p ≤ idealP + leftError := left
    _ ≤ (scale * idealQ + slack) + leftError := add_le_add_left privacy _
    _ ≤ (scale * (q + rightError) + slack) + leftError :=
      add_le_add_left (add_le_add_left (mul_le_mul_right right scale) slack) leftError
    _ = scale * q + (slack + leftError + scale * rightError) := by
      rw [mul_add]
      ac_rfl

end Stochastic.Privacy
