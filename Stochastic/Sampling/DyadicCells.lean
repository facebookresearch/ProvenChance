-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.ThresholdSearch
public import Stochastic.Randomness.EntropyBits

@[expose] public section

/-! Sampling an ordered dyadic cell partition. Integer binary search and
real boundary comparisons are proved to select the same cell on the ideal
support. Their law equality follows from the exact uniform quantizer law. -/

namespace Stochastic.DyadicCells

open MeasureTheory
open scoped ENNReal

structure Partition where
  cells : Nat
  total : Nat
  fuel : Nat
  cut : Nat → Nat
  cells_positive : 0 < cells
  total_positive : 0 < total
  enough : cells-1 < 2^fuel
  zero : cut 0 = 0
  endpoint : cut cells = total
  strict : ∀ i j, i < j → j ≤ cells → cut i < cut j

def Partition.probe (partition : Partition) (ticket : Nat) (i : Nat) : Bool :=
  decide (partition.cut i ≤ ticket)

theorem Partition.probe_zero (partition : Partition) (ticket : Nat) :
    partition.probe ticket 0 = true := by simp [Partition.probe, partition.zero]

theorem Partition.probe_endpoint (partition : Partition) (ticket : Fin partition.total) :
    partition.probe ticket.val partition.cells = false := by
  simp only [Partition.probe, partition.endpoint, decide_eq_false_iff_not]
  exact Nat.not_le_of_gt ticket.isLt

def Partition.native (partition : Partition) (ticket : Fin partition.total) : Fin partition.cells :=
  ThresholdSearch.decode partition.cells partition.fuel (partition.probe ticket.val)
    partition.cells_positive (partition.probe_zero ticket.val) (partition.probe_endpoint ticket)

theorem Partition.native_cell (partition : Partition) (ticket : Fin partition.total) :
    partition.cut (partition.native ticket).val ≤ ticket.val ∧
      ticket.val < partition.cut ((partition.native ticket).val+1) := by
  have h := ThresholdSearch.decode_cell partition.cells partition.fuel (partition.probe ticket.val)
    partition.cells_positive (partition.probe_zero ticket.val) (partition.probe_endpoint ticket) partition.enough
  simpa only [Partition.probe, decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le,
    Partition.native] using h

theorem Partition.cut_le (partition : Partition) {i j : Nat} (hij : i ≤ j) (hj : j ≤ partition.cells) :
    partition.cut i ≤ partition.cut j := by
  rcases Nat.lt_or_eq_of_le hij with h | rfl
  · exact (partition.strict i j h hj).le
  · rfl

theorem Partition.cut_bounds (partition : Partition) (i : Nat) (hi : i ≤ partition.cells) :
    partition.cut i ≤ partition.total := by
  rw [← partition.endpoint]
  exact partition.cut_le hi le_rfl

theorem Partition.native_eq_iff (partition : Partition) (ticket : Fin partition.total)
    (cell : Fin partition.cells) : partition.native ticket = cell ↔
      partition.cut cell.val ≤ ticket.val ∧ ticket.val < partition.cut (cell.val+1) := by
  constructor
  · rintro rfl
    exact partition.native_cell ticket
  · intro hcell
    have houtput := partition.native_cell ticket
    apply Fin.ext
    rcases lt_trichotomy (partition.native ticket).val cell.val with hlt | he | hgt
    · have hcut := partition.cut_le (by omega : (partition.native ticket).val+1 ≤ cell.val)
        cell.isLt.le
      omega
    · exact he
    · have hcut := partition.cut_le (by omega : cell.val+1 ≤ (partition.native ticket).val)
        (partition.native ticket).isLt.le
      omega

noncomputable def Partition.realProbe (partition : Partition) (x : ℝ) (i : Nat) : Bool :=
  decide ((partition.cut i : ℝ)/(partition.total : ℝ) ≤ x)

/-- Real comparisons define the ideal cell selection. Reduction modulo the
cell count only makes the function total outside its ideal support. -/
noncomputable def Partition.ideal (partition : Partition) (x : ℝ) : Fin partition.cells :=
  let output := ThresholdSearch.search (partition.realProbe x) partition.fuel ⟨0,partition.cells⟩
  ⟨output.lower%partition.cells,Nat.mod_lt _ partition.cells_positive⟩

theorem Partition.probe_index (partition : Partition) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) (i : Nat) :
    partition.probe (UnitUniform.index partition.total partition.total_positive x).val i =
      partition.realProbe x i := by
  have hN : (0 : ℝ) < partition.total := by exact_mod_cast partition.total_positive
  have hval : (UnitUniform.index partition.total partition.total_positive x).val =
      Nat.floor ((partition.total : ℝ)*x) := by
    simp only [UnitUniform.index, Nat.mod_eq_of_lt
      (UnitUniform.floor_lt partition.total partition.total_positive x hx)]
  simp only [Partition.probe, Partition.realProbe, hval]
  apply Bool.decide_congr
  rw [Nat.le_floor_iff (mul_nonneg hN.le hx.1), mul_comm (partition.total : ℝ) x]
  exact (div_le_iff₀ hN).symm

theorem Partition.ideal_eq (partition : Partition) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    partition.ideal x = partition.native (UnitUniform.index partition.total partition.total_positive x) := by
  have h := ThresholdSearch.search_congr
    (partition.probe (UnitUniform.index partition.total partition.total_positive x).val)
    (partition.realProbe x) (partition.probe_index x hx) partition.fuel ⟨0,partition.cells⟩
  have hn := (partition.native (UnitUniform.index partition.total partition.total_positive x)).isLt
  change (ThresholdSearch.search
    (partition.probe (UnitUniform.index partition.total partition.total_positive x).val)
    partition.fuel ⟨0,partition.cells⟩).lower < partition.cells at hn
  apply Fin.ext
  change (ThresholdSearch.search (partition.realProbe x) partition.fuel ⟨0,partition.cells⟩).lower %
    partition.cells = (ThresholdSearch.search
      (partition.probe (UnitUniform.index partition.total partition.total_positive x).val)
      partition.fuel ⟨0,partition.cells⟩).lower
  rw [← h]
  exact Nat.mod_eq_of_lt hn

theorem Partition.ideal_ae (partition : Partition) :
    partition.ideal =ᵐ[Probability.uniformUnit.measure]
      partition.native ∘ UnitUniform.index partition.total partition.total_positive :=
  (ae_restrict_mem measurableSet_Ico).mono (fun x hx => partition.ideal_eq x hx)

theorem Partition.aemeasurable_ideal (partition : Partition) :
    AEMeasurable partition.ideal Probability.uniformUnit.measure :=
  ((Measurable.of_discrete (f := partition.native)).comp
    (UnitUniform.measurable_index partition.total partition.total_positive)).aemeasurable.congr
      partition.ideal_ae.symm

/-- Equality of the executed integer decoder law and the real-boundary
selection law. This is a full distribution identity, rather than a distance
bound for a separately postulated sampling distribution. -/
theorem Partition.native_law (partition : Partition) :
    ((uniformLaw partition.total partition.total_positive).map partition.native).toMeasure =
      Probability.uniformUnit.measure.map partition.ideal := by
  calc
    ((uniformLaw partition.total partition.total_positive).map partition.native).toMeasure =
        (Probability.uniformUnit.measure.map
          (UnitUniform.index partition.total partition.total_positive)).map partition.native := by
      rw [UnitUniform.index_law, PMF.toMeasure_map _ _ (Measurable.of_discrete)]
    _ = Probability.uniformUnit.measure.map
        (partition.native ∘ UnitUniform.index partition.total partition.total_positive) :=
      Measure.map_map (Measurable.of_discrete) (UnitUniform.measurable_index _ _)
    _ = Probability.uniformUnit.measure.map partition.ideal := Measure.map_congr partition.ideal_ae.symm

theorem Partition.ideal_cell (partition : Partition) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (partition.cut (partition.ideal x).val : ℝ)/(partition.total : ℝ) ≤ x ∧
      x < (partition.cut ((partition.ideal x).val+1) : ℝ)/(partition.total : ℝ) := by
  rw [partition.ideal_eq x hx]
  have h := partition.native_cell (UnitUniform.index partition.total partition.total_positive x)
  have hL := partition.probe_index x hx
    (partition.native (UnitUniform.index partition.total partition.total_positive x)).val
  have hR := partition.probe_index x hx
    ((partition.native (UnitUniform.index partition.total partition.total_positive x)).val+1)
  have hbL : partition.probe (UnitUniform.index partition.total partition.total_positive x).val
      (partition.native (UnitUniform.index partition.total partition.total_positive x)).val = true := by
    exact decide_eq_true h.1
  have hbR : partition.probe (UnitUniform.index partition.total partition.total_positive x).val
      ((partition.native (UnitUniform.index partition.total partition.total_positive x)).val+1) = false := by
    exact decide_eq_false (Nat.not_le_of_gt h.2)
  rw [hL] at hbL
  rw [hR] at hbR
  exact ⟨of_decide_eq_true hbL,lt_of_not_ge (of_decide_eq_false hbR)⟩

theorem Partition.ideal_eq_iff (partition : Partition) (x : ℝ)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (cell : Fin partition.cells) :
    partition.ideal x = cell ↔
      (partition.cut cell.val : ℝ)/(partition.total : ℝ) ≤ x ∧
        x < (partition.cut (cell.val+1) : ℝ)/(partition.total : ℝ) := by
  constructor
  · rintro rfl
    exact partition.ideal_cell x hx
  · intro hcell
    have hout := partition.ideal_cell x hx
    have hN : 0 ≤ (partition.total : ℝ) := Nat.cast_nonneg _
    apply Fin.ext
    rcases lt_trichotomy (partition.ideal x).val cell.val with hlt | he | hgt
    · have hcut := partition.cut_le (by omega : (partition.ideal x).val+1 ≤ cell.val)
        cell.isLt.le
      have hdiv := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcut :
        (partition.cut ((partition.ideal x).val+1) : ℝ) ≤ partition.cut cell.val) hN
      linarith
    · exact he
    · have hcut := partition.cut_le (by omega : cell.val+1 ≤ (partition.ideal x).val)
        (partition.ideal x).isLt.le
      have hdiv := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcut :
        (partition.cut (cell.val+1) : ℝ) ≤ partition.cut (partition.ideal x).val) hN
      linarith

end Stochastic.DyadicCells
