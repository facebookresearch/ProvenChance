-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.PartialCDFLaw
@[expose] public section
namespace Stochastic.PartialCDFSearch
open MeasureTheory Set
open scoped ENNReal

def gatedOutput (cells fuel : Nat) (hpositive : 0 < cells) {N : Nat}
    (bounds : Nat → RawBounds) (tail : ℚ) (ticket : Fin N) : Option (Fin cells) :=
  if tail ≤ (ticket.val : ℚ)/N ∧ ((ticket.val : ℚ)+1)/N ≤ 1-tail then
    output cells fuel hpositive bounds ticket else none

def centralCuts (cells : Nat) (bounds : Nat → RawBounds) (tail : ℚ) : Finset Nat :=
  (Finset.range cells).filter (fun j => tail < (bounds j).upper ∧ (bounds j).lower < 1-tail)

theorem gated_output_sound (cells fuel : Nat) (hpositive : 0 < cells) {N : Nat}
    (bounds : Nat → RawBounds) (tail : ℚ) (ticket : Fin N) (i : Fin cells)
    (hi : gatedOutput cells fuel hpositive bounds tail ticket = some i) :
    output cells fuel hpositive bounds ticket = some i := by
  unfold gatedOutput at hi
  split_ifs at hi
  exact hi

theorem gated_failure_subset (cells fuel : Nat) (hpositive : 0 < cells)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hzero : (bounds 0).upper = 0) (hend : (bounds cells).lower = 1) (tail : ℚ) :
    {u : ℝ | u ∈ Ico 0 1 ∧
      gatedOutput cells fuel hpositive bounds tail (UnitUniform.index N hN u) = none} ⊆
      (Ico 0 ((tail : ℝ)+(N : ℝ)⁻¹) ∪ Ioo (1-(tail : ℝ)-(N : ℝ)⁻¹) 1) ∪
        ⋃ j ∈ centralCuts cells bounds tail, ambiguityInterval (bounds j) N := by
  rintro u ⟨hu,hfail⟩
  let ticket := UnitUniform.index N hN u
  have hc : u ∈ UnitUniform.cell ticket := by
    rw [← UnitUniform.preimage_cell N hN ticket]
    exact ⟨rfl,hu⟩
  change (ticket.val : ℝ)/N ≤ u ∧ u < ((ticket.val : ℝ)+1)/N at hc
  have he : ((ticket.val : ℝ)+1)/N = (ticket.val : ℝ)/N+(N : ℝ)⁻¹ := by ring
  by_cases hgate : tail ≤ (ticket.val : ℚ)/N ∧ ((ticket.val : ℚ)+1)/N ≤ 1-tail
  · have hf : output cells fuel hpositive bounds ticket = none := by
      change gatedOutput cells fuel hpositive bounds tail ticket = none at hfail
      simpa only [gatedOutput,hgate,and_self,↓reduceIte] using hfail
    obtain ⟨j,hj,hjc,ha⟩ := failure_has_ambiguous_cut cells fuel hpositive hbits
      bounds hzero hend ticket hf
    have hjcentral : j ∈ centralCuts cells bounds tail := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjc,
        hgate.1.trans_lt ha.1,ha.2.trans_le hgate.2⟩
    exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr
      ⟨hjcentral,ambiguous_cell_subset (bounds j) ticket ha hc⟩⟩)
  · have hbad : (ticket.val : ℚ)/N < tail ∨ 1-tail < ((ticket.val : ℚ)+1)/N := by
      by_cases hl : tail ≤ (ticket.val : ℚ)/N
      · exact Or.inr (lt_of_not_ge (fun hh => hgate ⟨hl,hh⟩))
      · exact Or.inl (lt_of_not_ge hl)
    apply Or.inl
    rcases hbad with hl | hh
    · have hlR := Rat.cast_lt (K := ℝ).mpr hl
      push_cast at hlR
      rw [he] at hc
      exact Or.inl ⟨hu.1,by linarith⟩
    · have hhR := Rat.cast_lt (K := ℝ).mpr hh
      push_cast at hhR
      rw [he] at hhR
      exact Or.inr ⟨by linarith,hu.2⟩

theorem gated_failure_measure_bound (cells fuel : Nat) (hpositive : 0 < cells)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hzero : (bounds 0).upper = 0) (hend : (bounds cells).lower = 1) (tail epsilon : ℚ)
    (hwidth : ∀ j, j < cells → tail < (bounds j).upper → (bounds j).lower < 1-tail →
      (bounds j).upper-(bounds j).lower ≤ epsilon) :
    volume {u : ℝ | u ∈ Ico 0 1 ∧
      gatedOutput cells fuel hpositive bounds tail (UnitUniform.index N hN u) = none} ≤
      2*ENNReal.ofReal ((tail : ℝ)+(N : ℝ)⁻¹)+
        cells*ENNReal.ofReal ((epsilon : ℝ)+2*(N : ℝ)⁻¹) := by
  have hcentral : volume (⋃ j ∈ centralCuts cells bounds tail, ambiguityInterval (bounds j) N) ≤
      cells*ENNReal.ofReal ((epsilon : ℝ)+2*(N : ℝ)⁻¹) := by
    apply (measure_biUnion_finset_le (centralCuts cells bounds tail)
      (fun j => ambiguityInterval (bounds j) N)).trans
    have hsum : ∑ j ∈ centralCuts cells bounds tail, volume (ambiguityInterval (bounds j) N) ≤
        ∑ _j ∈ centralCuts cells bounds tail, ENNReal.ofReal ((epsilon : ℝ)+2*(N : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro j hj
      have hm := Finset.mem_filter.mp hj
      have hw := Rat.cast_le (K := ℝ).mpr
        (hwidth j (Finset.mem_range.mp hm.1) hm.2.1 hm.2.2)
      push_cast at hw
      rw [ambiguityInterval,Real.volume_Ioo]
      apply ENNReal.ofReal_le_ofReal
      linarith
    apply hsum.trans
    rw [Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range cells)
    · exact zero_le
  apply (measure_mono (gated_failure_subset cells fuel hpositive hbits N hN
    bounds hzero hend tail)).trans
  apply (measure_union_le _ _).trans
  apply add_le_add ?_ hcentral
  apply (measure_union_le _ _).trans
  rw [Real.volume_Ico,Real.volume_Ioo,sub_zero]
  have he : 1-(1-(tail : ℝ)-(N : ℝ)⁻¹) = (tail : ℝ)+(N : ℝ)⁻¹ := by ring
  rw [he,two_mul]

end Stochastic.PartialCDFSearch
