-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Approximation

@[expose] public section

namespace Stochastic

open MeasureTheory
open scoped ENNReal BigOperators

/-- A declared rational source model with explicit finite support. The support
is a finset, so each atom is counted once. This is not an inference about an
unknown source from an empirical histogram. -/
structure SparseLaw (α : Type*) where
  support : Finset α
  mass : α → ℚ
  nonneg : ∀ value, 0 ≤ mass value
  outside : ∀ value, value ∉ support → mass value = 0
  sum_one : ∑ value ∈ support, mass value = 1

namespace SparseLaw

variable {α : Type*}

private theorem ofReal_rational_sum (support : Finset α) (f : α → ℚ)
    (hf : ∀ value ∈ support, 0 ≤ f value) :
    ENNReal.ofReal ((∑ value ∈ support, f value : ℚ) : ℝ) =
      ∑ value ∈ support, ENNReal.ofReal (f value : ℝ) := by
  have hcast : ((∑ value ∈ support, f value : ℚ) : ℝ) =
      ∑ value ∈ support, (f value : ℝ) := by norm_cast
  rw [hcast]
  exact ENNReal.ofReal_sum_of_nonneg (fun value hv => by exact_mod_cast hf value hv)

/-- Normalize integer weights once. The caller supplies the finite-support
property; the denominator is positive and cached by the constructor. -/
def ofCounts (support : Finset α) (counts : α → Nat)
    (houtside : ∀ value, value ∉ support → counts value = 0)
    (hpositive : 0 < ∑ value ∈ support, counts value) : SparseLaw α :=
  let total := ∑ value ∈ support, counts value
  { support := support
    mass := fun value => (counts value : ℚ) / (total : ℚ)
    nonneg := fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    outside := by
      intro value hv
      rw [houtside value hv]
      norm_num
    sum_one := by
      rw [← Finset.sum_div]
      have hsum : (∑ value ∈ support, (counts value : ℚ)) = (total : ℚ) := by
        dsimp only [total]
        push_cast
        rfl
      rw [hsum]
      apply div_self
      exact_mod_cast Nat.ne_of_gt hpositive }

def pointMass [DecidableEq α] (atom : α) : SparseLaw α :=
  ofCounts {atom} (fun value => if value = atom then 1 else 0)
    (by
      intro value hv
      have hne : value ≠ atom := by simpa only [Finset.mem_singleton] using hv
      simp only [hne, ite_false])
    (by simp)

noncomputable def pmf (law : SparseLaw α) : PMF α :=
  PMF.ofFinset (fun value => ENNReal.ofReal (law.mass value : ℝ)) law.support
    (by
      rw [← ofReal_rational_sum law.support law.mass (fun value _ => law.nonneg value), law.sum_one]
      norm_num)
    (by intro value hv; rw [law.outside value hv]; norm_num)

@[simp] theorem pmf_apply (law : SparseLaw α) (value : α) :
    law.pmf value = ENNReal.ofReal (law.mass value : ℝ) := rfl

def eventMass (law : SparseLaw α) (event : α → Prop) [DecidablePred event] : ℚ :=
  ∑ value ∈ law.support, if event value then law.mass value else 0

def baseMass (law : SparseLaw α) (weight : ℚ) (event : α → Prop) [DecidablePred event] : ℚ :=
  ∑ value ∈ law.support, if event value then weight else 0

/-- The exact positive-part defect against a constant reference atom mass.
Only the declared support is traversed, even for a 64-bit seed space. -/
def excess (law : SparseLaw α) (scale weight : ℚ) : ℚ :=
  ∑ value ∈ law.support, max 0 (law.mass value - scale * weight)

def worstEvent (law : SparseLaw α) (scale weight : ℚ) : Finset α :=
  law.support.filter (fun value => scale * weight < law.mass value)

theorem eventMass_nonneg (law : SparseLaw α) (event : α → Prop) [DecidablePred event] :
    0 ≤ law.eventMass event := by
  apply Finset.sum_nonneg
  intro value _
  split_ifs
  · exact law.nonneg value
  · exact le_refl _

theorem baseMass_nonneg (law : SparseLaw α) (weight : ℚ) (hw : 0 ≤ weight)
    (event : α → Prop) [DecidablePred event] : 0 ≤ law.baseMass weight event := by
  apply Finset.sum_nonneg
  intro value _
  split_ifs
  · exact hw
  · exact le_refl _

theorem excess_nonneg (law : SparseLaw α) (scale weight : ℚ) :
    0 ≤ law.excess scale weight :=
  Finset.sum_nonneg (fun _ _ => le_max_left _ _)

theorem event_probability (law : SparseLaw α) (event : α → Prop) [DecidablePred event] :
    law.pmf.toOuterMeasure {value | event value} =
      ENNReal.ofReal (law.eventMass event : ℝ) := by
  classical
  rw [PMF.toOuterMeasure_apply]
  rw [tsum_eq_sum (s := law.support) (fun value hv => by
    by_cases he : event value
    · rw [Set.indicator_of_mem he, pmf_apply, law.outside value hv]
      norm_num
    · exact Set.indicator_of_notMem he _)]
  unfold eventMass
  rw [ofReal_rational_sum law.support _ (fun value _ => by
    split_ifs
    · exact law.nonneg value
    · exact le_refl _)]
  apply Finset.sum_congr rfl
  intro value _
  by_cases he : event value <;> simp only [Set.indicator_apply, Set.mem_ofPred_eq, he, ite_true, ite_false,
    pmf_apply, Rat.cast_zero, ENNReal.ofReal_zero]

theorem selected_probability (law : SparseLaw α) (reference : PMF α)
    (weight : ℚ) (hw : 0 ≤ weight)
    (hmass : ∀ value, reference value = ENNReal.ofReal (weight : ℝ))
    (event : α → Prop) [DecidablePred event] :
    reference.toOuterMeasure (law.support.filter event : Set α) =
      ENNReal.ofReal (law.baseMass weight event : ℝ) := by
  classical
  rw [PMF.toOuterMeasure_apply_finset, Finset.sum_filter]
  unfold baseMass
  rw [ofReal_rational_sum law.support _ (fun value _ => by split_ifs <;> positivity)]
  apply Finset.sum_congr rfl
  intro value _
  by_cases he : event value <;> simp only [he, ite_true, ite_false, hmass,
    Rat.cast_zero, ENNReal.ofReal_zero]

theorem rational_event_bound (law : SparseLaw α) (scale weight : ℚ)
    (event : α → Prop) [DecidablePred event] :
    law.eventMass event ≤ scale * law.baseMass weight event + law.excess scale weight := by
  unfold eventMass baseMass excess
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro value _
  by_cases he : event value
  · simp only [he, ite_true]
    linarith [le_max_right 0 (law.mass value - scale * weight)]
  · simp only [he, ite_false, mul_zero, zero_add]
    exact le_max_left _ _

theorem approximation (law : SparseLaw α) (reference : PMF α)
    (scale weight : ℚ) (hg : 0 ≤ scale) (hw : 0 ≤ weight)
    (hmass : ∀ value, reference value = ENNReal.ofReal (weight : ℝ)) :
    LawApproximation law.pmf reference (ENNReal.ofReal (scale : ℝ))
      (ENNReal.ofReal (law.excess scale weight : ℝ)) := by
  classical
  constructor
  intro event
  have hgR : 0 ≤ (scale : ℝ) := by exact_mod_cast hg
  have hbaseR : 0 ≤ (law.baseMass weight (fun value => value ∈ event) : ℝ) := by
    exact_mod_cast law.baseMass_nonneg weight hw (fun value => value ∈ event)
  have hexR : 0 ≤ (law.excess scale weight : ℝ) := by
    exact_mod_cast law.excess_nonneg scale weight
  calc
    law.pmf.toOuterMeasure event =
        ENNReal.ofReal (law.eventMass (fun value => value ∈ event) : ℝ) :=
      law.event_probability (fun value => value ∈ event)
    _ ≤ ENNReal.ofReal ((scale * law.baseMass weight (fun value => value ∈ event) +
        law.excess scale weight : ℚ) : ℝ) :=
      ENNReal.ofReal_le_ofReal (by exact_mod_cast law.rational_event_bound scale weight (fun value => value ∈ event))
    _ = ENNReal.ofReal (scale : ℝ) *
        ENNReal.ofReal (law.baseMass weight (fun value => value ∈ event) : ℝ) +
        ENNReal.ofReal (law.excess scale weight : ℝ) := by
      push_cast
      rw [ENNReal.ofReal_add (mul_nonneg hgR hbaseR) hexR, ENNReal.ofReal_mul hgR]
    _ ≤ ENNReal.ofReal (scale : ℝ) * reference.toOuterMeasure event +
        ENNReal.ofReal (law.excess scale weight : ℝ) := by
      rw [← law.selected_probability reference weight hw hmass (fun value => value ∈ event)]
      gcongr
      intro value hv
      exact (Finset.mem_filter.mp hv).2

theorem excess_eq (law : SparseLaw α) (scale weight : ℚ) :
    law.excess scale weight =
      law.eventMass (fun value => scale * weight < law.mass value) -
        scale * law.baseMass weight (fun value => scale * weight < law.mass value) := by
  unfold excess eventMass baseMass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro value _
  by_cases h : scale * weight < law.mass value
  · simp only [h, ite_true]
    exact max_eq_right (by linarith)
  · simp only [h, ite_false, mul_zero, sub_zero]
    exact max_eq_left (by linarith)

/-- The positive-defect event witnesses optimality. An all-event contract
cannot use a smaller slack at the specified likelihood multiplier. -/
theorem excess_le_of_approximation (law : SparseLaw α) (reference : PMF α)
    (scale weight slack : ℚ) (hg : 0 ≤ scale) (hw : 0 ≤ weight) (hd : 0 ≤ slack)
    (hmass : ∀ value, reference value = ENNReal.ofReal (weight : ℝ))
    (h : LawApproximation law.pmf reference (ENNReal.ofReal (scale : ℝ))
      (ENNReal.ofReal (slack : ℝ))) : law.excess scale weight ≤ slack := by
  let event : α → Prop := fun value => scale * weight < law.mass value
  have hselected : (law.support.filter event : Set α) = {value | event value} := by
    ext value
    simp only [Finset.mem_coe, Finset.mem_filter]
    constructor
    · exact And.right
    · intro hv
      refine ⟨?_, hv⟩
      by_contra hs
      have hz := law.outside value hs
      change scale * weight < law.mass value at hv
      rw [hz] at hv
      exact (not_lt_of_ge (mul_nonneg hg hw)) hv
  have hreference : reference.toOuterMeasure {value | event value} =
      ENNReal.ofReal (law.baseMass weight event : ℝ) :=
    (congrArg (fun selected : Set α => reference.toOuterMeasure selected) hselected).symm.trans
      (law.selected_probability reference weight hw hmass event)
  have hgR : 0 ≤ (scale : ℝ) := by exact_mod_cast hg
  have hdR : 0 ≤ (slack : ℝ) := by exact_mod_cast hd
  have hbR : 0 ≤ (law.baseMass weight event : ℝ) := by
    exact_mod_cast law.baseMass_nonneg weight hw event
  have he := h.event_bound {value | event value}
  rw [law.event_probability event, hreference, ← ENNReal.ofReal_mul hgR,
    ← ENNReal.ofReal_add (mul_nonneg hgR hbR) hdR] at he
  have hr := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hgR hbR) hdR)).mp he
  have hq : law.eventMass (fun value => scale * weight < law.mass value) ≤
      scale * law.baseMass weight (fun value => scale * weight < law.mass value) + slack := by
    exact_mod_cast hr
  rw [law.excess_eq]
  linarith

/-- Exact characterization of every nonnegative rational slack, rather than
only a sufficient bound or an empirical estimate. -/
theorem approximation_iff (law : SparseLaw α) (reference : PMF α)
    (scale weight slack : ℚ) (hg : 0 ≤ scale) (hw : 0 ≤ weight) (hd : 0 ≤ slack)
    (hmass : ∀ value, reference value = ENNReal.ofReal (weight : ℝ)) :
    LawApproximation law.pmf reference (ENNReal.ofReal (scale : ℝ))
      (ENNReal.ofReal (slack : ℝ)) ↔ law.excess scale weight ≤ slack := by
  constructor
  · exact law.excess_le_of_approximation reference scale weight slack hg hw hd hmass
  · intro hslack
    constructor
    intro event
    have hr : (law.excess scale weight : ℝ) ≤ (slack : ℝ) := by exact_mod_cast hslack
    exact ((law.approximation reference scale weight hg hw hmass).event_bound event).trans
      (add_le_add (le_refl _) (ENNReal.ofReal_le_ofReal hr))

@[macro_inline] def certificate (law : SparseLaw α) (reference : PMF α)
    (scale weight : ℚ) (hg : 0 ≤ scale) (hw : 0 ≤ weight)
    (hmass : ∀ value, reference value = ENNReal.ofReal (weight : ℝ)) :
    LawCertificate law.pmf reference where
  scale := scale
  slack := law.excess scale weight
  scale_nonneg := hg
  slack_nonneg := law.excess_nonneg scale weight
  sound := law.approximation reference scale weight hg hw hmass

theorem certificate_optimal (law : SparseLaw α) (reference : PMF α)
    (scale weight : ℚ) (hg : 0 ≤ scale) (hw : 0 ≤ weight)
    (hmass : ∀ value, reference value = ENNReal.ofReal (weight : ℝ))
    (other : LawCertificate law.pmf reference) (hscale : other.scale = scale) :
    (law.certificate reference scale weight hg hw hmass).slack ≤ other.slack := by
  have hs := other.sound
  rw [hscale] at hs
  exact law.excess_le_of_approximation reference scale weight other.slack hg hw
    other.slack_nonneg hmass hs

end SparseLaw
end Stochastic
