-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketchSource
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
namespace Stochastic.CountSketch.Fixture
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

def entries : List Update :=
  [(0,3),(1,2),(2,7),(3,0),(8,11),(9,5),(0,4),(8,-13),(2,-4),(1,-2),(7,-6),(7,1)]

def source : EntropyVector.Words 2 := fun _ => 0

def batchSource : EntropyVector.Words (3*2) := fun i =>
  (#v[0,0,18446744073709551615,81985529216486895,
    18364758544493064720,987654321] : Vector UInt64 6)[i.val]

def support : Finset Key := {0,1,2,3,7,8,9}

theorem frequency_outside_support (key : Key) (hk : key ∉ support) :
    frequency key entries = 0 := by
  simp only [support,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  rcases hk with ⟨h0,h1,h2,h3,h7,h8,h9⟩
  simp [entries,frequency,Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h3,
    Ne.symm h7,Ne.symm h8,Ne.symm h9]

theorem energy_checked : offQueryEnergy (fun point => (frequency point entries : ℝ)) 2 = 103 := by
  unfold offQueryEnergy
  have hzero (point : Key) (_ : point ∈ Finset.univ) (hp : point ∉ support) :
      (if point = 2 then 0 else (frequency point entries : ℝ)^2) = 0 := by
    rw [frequency_outside_support point hp]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ support) hzero]
  norm_num [support,entries,frequency]

theorem source_query_checked : query (build 3 source entries) 2 = 8 := by
  with_unfolding_all decide

theorem source_bins_checked : (build 3 source entries).bins = #v[5,-2,0,0,-7,-8,0,0] := by
  with_unfolding_all decide

theorem second_row_checked :
    (build 3 (fun i => (#v[18446744073709551615,81985529216486895] : Vector UInt64 2)[i.val]) entries).bins =
      #v[0,2,-5,-7,3,5,0,0] := by
  with_unfolding_all decide

theorem median_checked : medianQuery 1 (buildRows 3 3 batchSource entries) 2 = 3 := by
  have hvalues : (fun row : Fin 3 => query (buildRows 3 3 batchSource entries)[row.val] 2) =
      (fun row : Fin 3 => (#v[8,3,-2] : Vector Int 3)[row.val]) := by
    funext row
    fin_cases row <;> with_unfolding_all decide
  unfold medianQuery
  rw [hvalues]
  simp only [Statistics.median,List.mergeSort_eq_insertionSort]
  norm_num [List.ofFn_succ,List.insertionSort_cons,List.insertionSort_nil,
    List.orderedInsert_cons,List.orderedInsert_nil]

theorem frequency_checked : frequency 2 entries = 3 := by decide

theorem unbiased_checked :
    (∫ words, (query (build 3 words entries) 2 : ℝ) ∂(EntropyVector.seedProgram 2).law.toMeasure) = 3 := by
  rw [query_unbiased 3 (by decide),frequency_checked]
  norm_num

theorem variance_checked :
    variance (errorValue 3 (fun point => (frequency point entries : ℝ)) 2)
      (EntropyVector.seedProgram 2).law.toMeasure = 103/8 := by
  rw [error_variance 3 (by decide),energy_checked]
  norm_num

theorem median_tail_checked :
    (EntropyVector.seedProgram (3*2)).law.toMeasure {words |
      (8 : ℝ) ≤ |(medianQuery 1 (buildRows 3 3 words entries) 2 : ℝ)-3|} ≤
      ENNReal.ofReal ((512/729 : ℚ) : ℝ) := by
  have h := median_error 1 3 (by decide) entries 2 8 (by norm_num)
    (by rw [energy_checked]; norm_num)
  norm_num only [frequency_checked] at h
  with_unfolding_all simpa only [Rat.cast_div,Rat.cast_ofNat] using h

end Stochastic.CountSketch.Fixture
