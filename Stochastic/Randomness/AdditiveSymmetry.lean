-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.LawApproxBind
@[expose] public section

namespace Stochastic.LawApproximation
open scoped ENNReal

/-- The discrete outer law is additive across any event and its complement. -/
theorem event_add_compl {α : Type*} (law : PMF α) (event : Set α) :
    law.toOuterMeasure event+law.toOuterMeasure eventᶜ=1 := by
  classical
  rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,← tsum_add]
  calc
    _ = ∑' value, law value := by
      apply tsum_congr
      intro value
      by_cases hv : value∈event
      · simp only [Set.indicator_of_mem hv,Set.indicator_of_notMem (show value∉eventᶜ from by simpa only [Set.mem_compl_iff,not_not] using hv),add_zero]
      · simp only [Set.indicator_of_notMem hv,Set.indicator_of_mem (show value∈eventᶜ from hv),zero_add]
    _ = 1 := law.tsum_coe

/-- Equal total mass makes an additive all-event defect symmetric. This
includes the failure event itself and needs no conditioning operation. -/
theorem additive_symm {α : Type*} {actual ideal : PMF α} {slack : ENNReal}
    (h : LawApproximation actual ideal 1 slack) : LawApproximation ideal actual 1 slack := by
  constructor
  intro event
  simp only [one_mul]
  by_cases hs : slack=∞
  · simp only [hs,add_top,le_top]
  have finite (law : PMF α) (s : Set α) : law.toOuterMeasure s≠∞ :=
    ne_of_lt ((probability_le_one law s).trans_lt ENNReal.one_lt_top)
  apply (ENNReal.toReal_le_toReal (finite ideal event) (ENNReal.add_ne_top.mpr ⟨finite actual event,hs⟩)).mp
  rw [ENNReal.toReal_add (finite actual event) hs]
  have hb₀ := h.event_bound eventᶜ
  simp only [one_mul] at hb₀
  have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite ideal eventᶜ,hs⟩) hb₀
  simp only [ENNReal.toReal_add (finite ideal eventᶜ) hs] at hb
  have ha := congrArg ENNReal.toReal (event_add_compl actual event)
  have hi := congrArg ENNReal.toReal (event_add_compl ideal event)
  rw [ENNReal.toReal_add (finite actual event) (finite actual eventᶜ),ENNReal.toReal_one] at ha
  rw [ENNReal.toReal_add (finite ideal event) (finite ideal eventᶜ),ENNReal.toReal_one] at hi
  linarith

end Stochastic.LawApproximation
