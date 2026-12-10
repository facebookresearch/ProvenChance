-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountMinAnalysis
public import Stochastic.Statistics.SeededTrials
public import Mathlib.Data.Finset.Lattice.Fold
@[expose] public section
namespace Stochastic.CountMin
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem excess_tail (b : Nat) (hb : b ≤ 32) (key : Key) (entries : List Update)
    (threshold : ℝ) (ht : 0 < threshold) :
    (EntropyVector.seedProgram 1).law.toMeasure {source | threshold ≤ excess b key entries source} ≤
      ENNReal.ofReal (((mass entries : ℝ)-(frequency key entries : ℝ))/
        (((2^b : Nat) : ℝ)*threshold)) := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (excess_nonneg b key entries))
    ((excess_memLp b key entries 1).integrable (by norm_num)) threshold
  rw [excess_integral b hb key entries] at h
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (by positivity : 0 < ((2^b : Nat) : ℝ)*threshold)).mpr
  have hB : 0 < ((2^b : Nat) : ℝ) := by exact_mod_cast Nat.two_pow_pos b
  have hm := (mul_le_mul_of_nonneg_left h hB.le)
  have hs : ((2^b : Nat) : ℝ)*
      (((mass entries : ℝ)-(frequency key entries : ℝ))/((2^b : Nat) : ℝ)) =
      (mass entries : ℝ)-(frequency key entries : ℝ) := by field_simp
  rw [hs] at hm
  nlinarith

def buildRows (rows b : Nat) (source : EntropyVector.Words (rows*1))
    (entries : List Update) : Vector (Row b) rows :=
  Vector.ofFn fun row => build b (SeededTrials.blockEquiv rows 1 source row) entries

def minimumQuery {rows b : Nat} (hrows : 0 < rows) (sketches : Vector (Row b) rows) (key : Key) : Nat :=
  Finset.univ.inf' ⟨⟨0,hrows⟩,Finset.mem_univ _⟩ (fun row : Fin rows => query sketches[row.val] key)

theorem minimum_le_row {rows b : Nat} (hrows : 0 < rows) (sketches : Vector (Row b) rows)
    (key : Key) (row : Fin rows) : minimumQuery hrows sketches key ≤ query sketches[row.val] key := by
  exact Finset.inf'_le _ (Finset.mem_univ row)

theorem minimum_no_underestimate (rows b : Nat) (hrows : 0 < rows)
    (source : EntropyVector.Words (rows*1)) (entries : List Update) (key : Key) :
    frequency key entries ≤ minimumQuery hrows (buildRows rows b source entries) key := by
  apply Finset.le_inf'
  intro row _
  simp only [buildRows,Vector.getElem_ofFn]
  exact no_underestimate b _ entries key

end Stochastic.CountMin

namespace Stochastic.CountMin
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem minimum_excess_le_row (rows b : Nat) (hrows : 0 < rows)
    (source : EntropyVector.Words (rows*1)) (entries : List Update) (key : Key) (row : Fin rows) :
    (minimumQuery hrows (buildRows rows b source entries) key : ℝ)-(frequency key entries : ℝ) ≤
      excess b key entries (SeededTrials.blockEquiv rows 1 source row) := by
  have h := Nat.cast_le (α := ℝ).mpr
    (minimum_le_row hrows (buildRows rows b source entries) key row)
  simp only [buildRows,Vector.getElem_ofFn,query_decomposition,Nat.cast_add] at h
  with_unfolding_all change
    (minimumQuery hrows (buildRows rows b source entries) key : ℝ) ≤
      (frequency key entries : ℝ)+excess b key entries (SeededTrials.blockEquiv rows 1 source row) at h
  linarith

theorem measurable_blocks (rows : Nat) : Measurable (SeededTrials.blockEquiv rows 1) := by
  exact measurable_pi_iff.mpr fun row => measurable_pi_iff.mpr fun word =>
    measurable_pi_apply (finProdFinEquiv (row,word))

theorem blocks_measure (rows : Nat) :
    (EntropyVector.seedProgram (rows*1)).law.toMeasure.map (SeededTrials.blockEquiv rows 1) =
      Measure.pi (fun _ : Fin rows => (EntropyVector.seedProgram 1).law.toMeasure) := by
  rw [PMF.toMeasure_map _ _ (measurable_blocks rows),SeededTrials.block_law,Program.law_iid_toMeasure]

theorem all_rows_bad_mass (rows b : Nat) (entries : List Update) (key : Key) (threshold : ℝ) :
    (EntropyVector.seedProgram (rows*1)).law.toMeasure {source |
      ∀ row : Fin rows, threshold ≤ excess b key entries (SeededTrials.blockEquiv rows 1 source row)} =
      ((EntropyVector.seedProgram 1).law.toMeasure {source | threshold ≤ excess b key entries source})^rows := by
  let bad : Set (EntropyVector.Words 1) := {source | threshold ≤ excess b key entries source}
  have hs : MeasurableSet bad := measurableSet_le measurable_const (excess_measurable b key entries)
  have he : {source : EntropyVector.Words (rows*1) |
      ∀ row : Fin rows, threshold ≤ excess b key entries (SeededTrials.blockEquiv rows 1 source row)} =
      (SeededTrials.blockEquiv rows 1) ⁻¹' Set.pi Set.univ (fun _ : Fin rows => bad) := by
    ext source
    simp [bad]
  rw [he,← Measure.map_apply (measurable_blocks rows) (MeasurableSet.univ_pi (fun _ => hs)),
    blocks_measure,Measure.pi_pi]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem minimum_error (rows b : Nat) (hrows : 0 < rows) (hb : b ≤ 32)
    (entries : List Update) (key : Key) (threshold : ℝ) (ht : 0 < threshold) :
    (EntropyVector.seedProgram (rows*1)).law.toMeasure {source |
      threshold ≤ (minimumQuery hrows (buildRows rows b source entries) key : ℝ)-
        (frequency key entries : ℝ)} ≤
      (ENNReal.ofReal (((mass entries : ℝ)-(frequency key entries : ℝ))/
        (((2^b : Nat) : ℝ)*threshold)))^rows := by
  have hsub : {source : EntropyVector.Words (rows*1) |
      threshold ≤ (minimumQuery hrows (buildRows rows b source entries) key : ℝ)-
        (frequency key entries : ℝ)} ⊆
      {source | ∀ row : Fin rows,
        threshold ≤ excess b key entries (SeededTrials.blockEquiv rows 1 source row)} := by
    intro source h row
    exact h.trans (minimum_excess_le_row rows b hrows source entries key row)
  calc
    _ ≤ _ := measure_mono hsub
    _ = _ := all_rows_bad_mass rows b entries key threshold
    _ ≤ _ := pow_le_pow_left' (excess_tail b hb key entries threshold ht) rows

end Stochastic.CountMin
