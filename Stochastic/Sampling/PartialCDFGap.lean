-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.PartialCDFSearch
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
@[expose] public section
namespace Stochastic.PartialCDFSearch
open MeasureTheory Set
open scoped ENNReal

def ambiguous {N : Nat} (bounds : RawBounds) (ticket : Fin N) : Prop :=
  (ticket.val : ℚ)/N < bounds.upper ∧ bounds.lower < ((ticket.val : ℚ)+1)/N

/-- A search accepts whenever no internal cut overlaps the ticket interval. -/
theorem output_complete (cells fuel : Nat) (hpositive : 0 < cells)
    (hbits : cells-1 < 2^fuel) {N : Nat} (bounds : Nat → RawBounds)
    (hzero : (bounds 0).upper = 0) (hend : (bounds cells).lower = 1)
    (ticket : Fin N)
    (hgood : ∀ j, 0 < j → j < cells →
      (bounds j).upper ≤ (ticket.val : ℚ)/N ∨
        ((ticket.val : ℚ)+1)/N ≤ (bounds j).lower) :
    ∃ i, output cells fuel hpositive bounds ticket = some i := by
  let i := candidate cells fuel hpositive bounds ticket
  have hprobes : enclosureProbe cells bounds ticket i.val = true ∧
      enclosureProbe cells bounds ticket (i.val+1) = false := by
    exact ThresholdSearch.decode_cell cells fuel (enclosureProbe cells bounds ticket) hpositive
      (by simp only [enclosureProbe,↓reduceIte])
      (by
        have hn : cells ≠ 0 := Nat.ne_of_gt hpositive
        simp only [enclosureProbe,hn,↓reduceIte,le_refl]) hbits
  have hlower : (bounds i.val).upper ≤ (ticket.val : ℚ)/N := by
    by_cases hz : i.val=0
    · rw [hz,hzero]
      positivity
    · simpa only [enclosureProbe,hz,not_le_of_gt i.isLt,↓reduceIte,decide_eq_true_eq]
        using hprobes.1
  have hupper : ((ticket.val : ℚ)+1)/N ≤ (bounds (i.val+1)).lower := by
    by_cases he : i.val+1=cells
    · rw [he,hend]
      have hN : (0 : ℚ) < N := by exact_mod_cast (Nat.zero_le ticket.val).trans_lt ticket.isLt
      apply (div_le_one hN).mpr
      exact_mod_cast Nat.succ_le_of_lt ticket.isLt
    · have hnext : i.val+1 < cells := by have := i.isLt; omega
      have hnot : ¬ (bounds (i.val+1)).upper ≤ (ticket.val : ℚ)/N := by
        have hz : i.val+1 ≠ 0 := by omega
        simpa only [enclosureProbe,hz,not_le_of_gt hnext,↓reduceIte,decide_eq_false_iff_not]
          using hprobes.2
      exact (hgood (i.val+1) (by omega) hnext).resolve_left hnot
  refine ⟨i,?_⟩
  dsimp only [output]
  exact ite_eq_left ⟨hlower,hupper⟩

theorem failure_has_ambiguous_cut (cells fuel : Nat) (hpositive : 0 < cells)
    (hbits : cells-1 < 2^fuel) {N : Nat} (bounds : Nat → RawBounds)
    (hzero : (bounds 0).upper = 0) (hend : (bounds cells).lower = 1)
    (ticket : Fin N) (hfail : output cells fuel hpositive bounds ticket = none) :
    ∃ j, 0 < j ∧ j < cells ∧ ambiguous (bounds j) ticket := by
  by_contra hn
  have hgood : ∀ j, 0 < j → j < cells →
      (bounds j).upper ≤ (ticket.val : ℚ)/N ∨
        ((ticket.val : ℚ)+1)/N ≤ (bounds j).lower := by
    intro j hj hc
    by_contra h
    push Not at h
    exact hn ⟨j,hj,hc,h⟩
  obtain ⟨i,hi⟩ := output_complete cells fuel hpositive hbits bounds hzero hend ticket hgood
  rw [hfail] at hi
  contradiction

theorem ambiguous_cell_subset {N : Nat} (bounds : RawBounds) (ticket : Fin N)
    (ha : ambiguous bounds ticket) :
    UnitUniform.cell ticket ⊆
      Ioo ((bounds.lower : ℝ)-(N : ℝ)⁻¹) ((bounds.upper : ℝ)+(N : ℝ)⁻¹) := by
  intro u hu
  have hl := Rat.cast_lt (K := ℝ).mpr ha.1
  have hh := Rat.cast_lt (K := ℝ).mpr ha.2
  push_cast at hl hh
  change (ticket.val : ℝ)/N ≤ u ∧ u < ((ticket.val : ℝ)+1)/N at hu
  have he : ((ticket.val : ℝ)+1)/N = (ticket.val : ℝ)/N+(N : ℝ)⁻¹ := by ring
  rw [he] at hu hh
  constructor <;> linarith

noncomputable def ambiguityInterval (bounds : RawBounds) (N : Nat) : Set ℝ :=
  Ioo ((bounds.lower : ℝ)-(N : ℝ)⁻¹) ((bounds.upper : ℝ)+(N : ℝ)⁻¹)

theorem failure_subset_intervals (cells fuel : Nat) (hpositive : 0 < cells)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hzero : (bounds 0).upper = 0) (hend : (bounds cells).lower = 1) :
    {u : ℝ | u ∈ Ico 0 1 ∧
      output cells fuel hpositive bounds (UnitUniform.index N hN u) = none} ⊆
      ⋃ j ∈ Finset.range cells, ambiguityInterval (bounds j) N := by
  rintro u ⟨hu,hfail⟩
  let ticket := UnitUniform.index N hN u
  have hc : u ∈ UnitUniform.cell ticket := by
    rw [← UnitUniform.preimage_cell N hN ticket]
    exact ⟨rfl,hu⟩
  obtain ⟨j,hj,hjc,ha⟩ := failure_has_ambiguous_cut cells fuel hpositive hbits
    bounds hzero hend ticket hfail
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr
    ⟨Finset.mem_range.mpr hjc,ambiguous_cell_subset (bounds j) ticket ha hc⟩⟩

/-- No conditioning: every failed ticket is charged to an expanded CDF cut. -/
theorem failure_measure_bound (cells fuel : Nat) (hpositive : 0 < cells)
    (hbits : cells-1 < 2^fuel) (N : Nat) (hN : 0 < N) (bounds : Nat → RawBounds)
    (hzero : (bounds 0).upper = 0) (hend : (bounds cells).lower = 1) :
    volume {u : ℝ | u ∈ Ico 0 1 ∧
      output cells fuel hpositive bounds (UnitUniform.index N hN u) = none} ≤
      ∑ j ∈ Finset.range cells,
        ENNReal.ofReal (((bounds j).upper : ℝ)-(bounds j).lower+2*(N : ℝ)⁻¹) := by
  apply (measure_mono (failure_subset_intervals cells fuel hpositive hbits N hN
    bounds hzero hend)).trans
  apply (measure_biUnion_finset_le (Finset.range cells)
    (fun j => ambiguityInterval (bounds j) N)).trans
  apply Finset.sum_le_sum
  intro j _
  rw [ambiguityInterval,Real.volume_Ioo]
  apply le_of_eq
  congr 1
  ring

end Stochastic.PartialCDFSearch
