-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Approximation

@[expose] public section

/-! Sharp total variation for finite PMFs. Every event is bounded and an
explicit positive-defect event attains the bound. The sharp all-event
contract transfers through injective output encodings, including Float. -/


namespace Stochastic.FiniteVariation

open MeasureTheory
open scoped BigOperators ENNReal

variable {α β : Type*} [Fintype α]

noncomputable def atom (law : PMF α) (value : α) : ℝ := (law value).toReal

noncomputable def event (law : PMF α) (s : Set α) : ℝ :=
  ∑ value : α, s.indicator (atom law) value

noncomputable def distance (p q : PMF α) : ℝ :=
  (∑ value : α, |atom p value-atom q value|)/2

theorem sum_atom (law : PMF α) : (∑ value : α, atom law value) = 1 := by
  unfold atom
  have h := congrArg ENNReal.toReal law.tsum_coe
  rw [tsum_fintype,ENNReal.toReal_sum (fun value _ => law.apply_ne_top value)] at h
  exact h

theorem event_probability (law : PMF α) (s : Set α) :
    (law.toOuterMeasure s).toReal = event law s := by
  classical
  unfold event
  rw [PMF.toOuterMeasure_apply,tsum_fintype]
  rw [ENNReal.toReal_sum (fun value _ => by
    by_cases h : value ∈ s
    · simp only [Set.indicator_of_mem h]
      exact law.apply_ne_top value
    · simp only [Set.indicator_of_notMem h]
      exact ENNReal.zero_ne_top)]
  apply Finset.sum_congr rfl
  intro value _
  by_cases h : value ∈ s
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    rfl
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,ENNReal.toReal_zero]

theorem distance_nonneg (p q : PMF α) : 0 ≤ distance p q :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)

theorem distance_symm (p q : PMF α) : distance q p = distance p q := by
  unfold distance
  simp_rw [abs_sub_comm]

theorem positive_parts (p q : PMF α) :
    (∑ value : α, max (atom p value-atom q value) 0) = distance p q := by
  have hp (x : ℝ) : max x 0 = (|x|+x)/2 := by
    by_cases h : 0 ≤ x
    · rw [max_eq_left h,abs_of_nonneg h]
      ring
    · rw [max_eq_right (le_of_not_ge h),abs_of_nonpos (le_of_not_ge h)]
      ring
  simp_rw [hp]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,sum_atom,sum_atom,
    sub_self,add_zero]
  rfl

theorem event_difference (p q : PMF α) (s : Set α) :
    event p s-event q s = ∑ value : α, s.indicator (fun x => atom p x-atom q x) value := by
  classical
  unfold event
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro value _
  by_cases h : value ∈ s
  · simp only [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h,sub_self]

theorem event_difference_le (p q : PMF α) (s : Set α) :
    event p s-event q s ≤ distance p q := by
  classical
  rw [event_difference,← positive_parts]
  apply Finset.sum_le_sum
  intro value _
  by_cases h : value ∈ s
  · simp only [Set.indicator_of_mem h]
    exact le_max_left _ _
  · simp only [Set.indicator_of_notMem h]
    exact le_max_right _ _

theorem event_difference_abs_le (p q : PMF α) (s : Set α) :
    |event p s-event q s| ≤ distance p q := by
  apply abs_le.mpr
  constructor
  · have h := event_difference_le q p s
    rw [distance_symm] at h
    linarith
  · exact event_difference_le p q s

theorem attained (p q : PMF α) :
    event p {value | atom q value < atom p value}-
      event q {value | atom q value < atom p value} = distance p q := by
  classical
  rw [event_difference,← positive_parts]
  apply Finset.sum_congr rfl
  intro value _
  by_cases h : atom q value < atom p value
  · have hd : 0 ≤ atom p value-atom q value := sub_nonneg.mpr (le_of_lt h)
    have hm : value ∈ {x | atom q x < atom p x} := h
    simp only [Set.indicator_of_mem hm,max_eq_left hd]
  · have hd : atom p value-atom q value ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
    have hm : value ∉ {x | atom q x < atom p x} := h
    simp only [Set.indicator_of_notMem hm,max_eq_right hd]

theorem support_distance (p q : PMF α) (s : Set α)
    (houtside : ∀ value, value ∉ s → atom p value = 0)
    (hinside : ∀ value, value ∈ s → atom q value ≤ atom p value) :
    distance p q = 1-event q s := by
  classical
  have hm : event p s = 1 := by
    rw [← sum_atom p]
    unfold event
    apply Finset.sum_congr rfl
    intro value _
    by_cases h : value ∈ s
    · simp only [Set.indicator_of_mem h]
    · simp only [Set.indicator_of_notMem h,houtside value h]
  have hd : distance p q = event p s-event q s := by
    rw [← positive_parts,event_difference]
    apply Finset.sum_congr rfl
    intro value _
    by_cases h : value ∈ s
    · simp only [Set.indicator_of_mem h,max_eq_left (sub_nonneg.mpr (hinside value h))]
    · have hn : 0 ≤ atom q value := ENNReal.toReal_nonneg
      simp only [Set.indicator_of_notMem h,houtside value h,zero_sub,max_eq_right (neg_nonpos.mpr hn)]
  rw [hd,hm]

end Stochastic.FiniteVariation

namespace Stochastic

/-- A sharp all-event bound, with an event that attains it. This also works
for Float, which need not carry a Fintype instance. -/
structure ExactTotalVariation {α : Type*} (p q : PMF α) (bound : ℝ) : Prop where
  event_bound : ∀ s : Set α, |(p.toOuterMeasure s).toReal-(q.toOuterMeasure s).toReal| ≤ bound
  attained : ∃ s : Set α, |(p.toOuterMeasure s).toReal-(q.toOuterMeasure s).toReal| = bound

theorem FiniteVariation.exact {α : Type*} [Fintype α] (p q : PMF α) :
    ExactTotalVariation p q (FiniteVariation.distance p q) := by
  constructor
  · intro s
    rw [FiniteVariation.event_probability,FiniteVariation.event_probability]
    exact FiniteVariation.event_difference_abs_le p q s
  · refine ⟨{value | FiniteVariation.atom q value < FiniteVariation.atom p value},?_⟩
    rw [FiniteVariation.event_probability,FiniteVariation.event_probability,FiniteVariation.attained,
      abs_of_nonneg (FiniteVariation.distance_nonneg p q)]

theorem ExactTotalVariation.map_injective {α β : Type*} {p q : PMF α} {bound : ℝ}
    (h : ExactTotalVariation p q bound) (f : α → β) (hf : Function.Injective f) :
    ExactTotalVariation (p.map f) (q.map f) bound := by
  constructor
  · intro s
    rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
    exact h.event_bound (f ⁻¹' s)
  · obtain ⟨s,hs⟩ := h.attained
    refine ⟨f '' s,?_⟩
    rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply,Set.preimage_image_eq s hf]
    exact hs

end Stochastic
