-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.AdditiveSymmetry
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
@[expose] public section

namespace Stochastic.LawApproximation
open MeasureTheory
open scoped ENNReal

theorem event_real_le {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {actual ideal : PMF α} (slack : ℝ) (hslack : 0 ≤ slack)
    (h : LawApproximation actual ideal 1 (ENNReal.ofReal slack)) (event : Set α) (hset : MeasurableSet event) :
    actual.toMeasure.real event ≤ ideal.toMeasure.real event+slack := by
  have hb := h.event_bound event
  rw [one_mul,← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hset,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hset] at hb
  have hf : ideal.toMeasure event+ENNReal.ofReal slack≠∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩
  have hr := ENNReal.toReal_mono hf hb
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hslack] at hr
  exact hr

/-- Mathlib's total-variation distance uses the full norm (range [0,2] for
probabilities). Dividing by two gives the usual probability-TV convention. -/
theorem probability_tv_le {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {actual ideal : PMF α} (slack : ℝ) (hslack : 0 ≤ slack)
    (h : LawApproximation actual ideal 1 (ENNReal.ofReal slack)) :
    tvDist actual.toMeasure ideal.toMeasure/2 ≤ slack := by
  obtain ⟨event,he⟩ := exists_isHahnDecomposition actual.toMeasure ideal.toMeasure
  rw [he.tvDist_eq]
  have h₁ := event_real_le slack hslack h.additive_symm event he.measurableSet
  have h₂ := event_real_le slack hslack h eventᶜ he.measurableSet.compl
  linarith

end Stochastic.LawApproximation
