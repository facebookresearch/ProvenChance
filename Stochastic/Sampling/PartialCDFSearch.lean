-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.ThresholdSearch
public import Stochastic.Sampling.Uniform
public import Stochastic.Sampling.PartialRoundLaw
@[expose] public section
namespace Stochastic.PartialCDFSearch
open MeasureTheory Set
open scoped ENNReal

/-- A finite target quantile partition, with exact endpoints and ordered cuts. -/
structure Partition (cells : Nat) where
  positive : 0 < cells
  cut : Nat → ℝ
  monotone : Monotone cut
  first : cut 0 = 0
  last : cut cells = 1

structure RawBounds where
  lower : ℚ
  upper : ℚ

noncomputable def Partition.probe {cells : Nat} (partition : Partition cells) (u : ℝ) : Nat → Bool :=
  fun i => decide (partition.cut i ≤ u)

noncomputable def Partition.index {cells : Nat} (partition : Partition cells)
    (fuel : Nat) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : Fin cells :=
  ThresholdSearch.decode cells fuel (partition.probe u) partition.positive
    (by simp only [Partition.probe,partition.first,decide_eq_true_eq]; exact hu.1)
    (by simp only [Partition.probe,partition.last,decide_eq_false_iff_not]; exact not_le.mpr hu.2)

theorem Partition.index_cell {cells : Nat} (partition : Partition cells)
    (fuel : Nat) (hbits : cells-1 < 2^fuel) (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
    partition.cut (partition.index fuel u hu).val ≤ u ∧
      u < partition.cut ((partition.index fuel u hu).val+1) := by
  have h := ThresholdSearch.decode_cell cells fuel (partition.probe u) partition.positive
    (by simp only [Partition.probe,partition.first,decide_eq_true_eq]; exact hu.1)
    (by simp only [Partition.probe,partition.last,decide_eq_false_iff_not]; exact not_le.mpr hu.2) hbits
  simpa only [Partition.index,Partition.probe,decide_eq_true_eq,decide_eq_false_iff_not,not_le] using h

theorem Partition.cell_unique {cells : Nat} (partition : Partition cells)
    (u : ℝ) (i j : Fin cells)
    (hi : partition.cut i.val ≤ u ∧ u < partition.cut (i.val+1))
    (hj : partition.cut j.val ≤ u ∧ u < partition.cut (j.val+1)) : i=j := by
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have h := partition.monotone (show i.val+1 ≤ j.val by omega)
    linarith
  · have h := partition.monotone (show j.val+1 ≤ i.val by omega)
    linarith

/-- Sentinel probes guarantee a finite search result even if enclosures overlap. -/
def enclosureProbe (cells : Nat) {N : Nat} (bounds : Nat → RawBounds)
    (ticket : Fin N) : Nat → Bool :=
  fun i => if i=0 then true else if cells ≤ i then false else
    decide ((bounds i).upper ≤ (ticket.val : ℚ)/N)

def candidate (cells fuel : Nat) (hpositive : 0 < cells) {N : Nat}
    (bounds : Nat → RawBounds) (ticket : Fin N) : Fin cells :=
  ThresholdSearch.decode cells fuel (enclosureProbe cells bounds ticket) hpositive
    (by simp only [enclosureProbe,↓reduceIte])
    (by
      have hn : cells ≠ 0 := Nat.ne_of_gt hpositive
      simp only [enclosureProbe,hn,↓reduceIte,le_refl])

def output (cells fuel : Nat) (hpositive : 0 < cells) {N : Nat}
    (bounds : Nat → RawBounds) (ticket : Fin N) : Option (Fin cells) :=
  let i := candidate cells fuel hpositive bounds ticket
  if (bounds i.val).upper ≤ (ticket.val : ℚ)/N ∧
      ((ticket.val : ℚ)+1)/N ≤ (bounds (i.val+1)).lower then some i else none

theorem output_sound {cells N : Nat} (partition : Partition cells) (fuel : Nat)
    (bounds : Nat → RawBounds)
    (hsound : ∀ j, ((bounds j).lower : ℝ) ≤ partition.cut j ∧
      partition.cut j ≤ ((bounds j).upper : ℝ))
    (ticket : Fin N) (u : ℝ)
    (hu : u ∈ UnitUniform.cell ticket) (i : Fin cells)
    (hi : output cells fuel partition.positive bounds ticket=some i) :
    partition.cut i.val ≤ u ∧ u < partition.cut (i.val+1) := by
  dsimp only [output] at hi
  split_ifs at hi with h
  · have he := Option.some.inj hi
    rw [← he]
    have hl := Rat.cast_le (K := ℝ).mpr h.1
    have hh := Rat.cast_le (K := ℝ).mpr h.2
    push_cast at hl hh
    exact ⟨((hsound _).2.trans hl).trans hu.1,
      hu.2.trans_le (hh.trans (hsound _).1)⟩

theorem accepted_eq_index {cells N : Nat} (partition : Partition cells) (fuel : Nat)
    (hbits : cells-1 < 2^fuel) (bounds : Nat → RawBounds)
    (hsound : ∀ j, ((bounds j).lower : ℝ) ≤ partition.cut j ∧
      partition.cut j ≤ ((bounds j).upper : ℝ))
    (ticket : Fin N) (u : ℝ) (hu : u ∈ UnitUniform.cell ticket) (i : Fin cells)
    (hi : output cells fuel partition.positive bounds ticket=some i) :
    i = partition.index fuel u
      (UnitUniform.cell_subset N ((Nat.zero_le ticket.val).trans_lt ticket.isLt) ticket hu) := by
  exact partition.cell_unique u i _ (output_sound partition fuel bounds hsound ticket u hu i hi)
    (partition.index_cell fuel hbits u
      (UnitUniform.cell_subset N ((Nat.zero_le ticket.val).trans_lt ticket.isLt) ticket hu))

end Stochastic.PartialCDFSearch
