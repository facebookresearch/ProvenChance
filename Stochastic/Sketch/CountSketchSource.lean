-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketchConcentration
public import Stochastic.Sketch.CountSketchStreaming
public import Stochastic.Randomness.Approximation
@[expose] public section
namespace Stochastic.CountSketch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem measurable_wordFunction {n : Nat} {α : Type*} [MeasurableSpace α]
    (f : EntropyVector.Words n → α) : Measurable f := by
  let : Finite (EntropyVector.Words n) := finite_words n
  exact measurable_of_finite _

theorem measurable_blocks (rows : Nat) : Measurable (SeededTrials.blockEquiv rows 2) := by
  exact measurable_pi_iff.mpr fun row => measurable_pi_iff.mpr fun word =>
    measurable_pi_apply (finProdFinEquiv (row,word))

theorem blocks_measure (rows : Nat) :
    (EntropyVector.seedProgram (rows*2)).law.toMeasure.map (SeededTrials.blockEquiv rows 2) =
      Measure.pi (fun _ : Fin rows => (EntropyVector.seedProgram 2).law.toMeasure) := by
  rw [PMF.toMeasure_map _ _ (measurable_blocks rows),SeededTrials.block_law,Program.law_iid_toMeasure]

theorem median_error (half b : Nat) (hb : b < 32) (entries : List Update) (q : Key)
    (threshold : ℝ) (ht : 0 < threshold)
    (hquarter : offQueryEnergy (fun point => (frequency point entries : ℝ)) q/
      (((2^b : Nat) : ℝ)*threshold^2) ≤ 1/4) :
    (EntropyVector.seedProgram ((2*half+1)*2)).law.toMeasure {source |
      threshold ≤ |(medianQuery half (buildRows (2*half+1) b source entries) q : ℝ)-
        (frequency q entries : ℝ)|} ≤
      ENNReal.ofReal (((8/9 : ℚ)^(2*half+1) : ℚ) : ℝ) := by
  let event : Set (Fin (2*half+1) → EntropyVector.Words 2) := {sources |
    threshold ≤ |Statistics.median half (fun row => (query (build b (sources row) entries) q : ℝ))-
      (frequency q entries : ℝ)|}
  have hs : MeasurableSet event := by
    let : Finite (EntropyVector.Words 2) := finite_words 2
    exact measurableSet_le measurable_const (measurable_of_finite _)
  have he : {source : EntropyVector.Words ((2*half+1)*2) |
      threshold ≤ |(medianQuery half (buildRows (2*half+1) b source entries) q : ℝ)-
        (frequency q entries : ℝ)|} = (SeededTrials.blockEquiv (2*half+1) 2) ⁻¹' event := by
    ext source
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,medianQuery_cast,buildRows,Vector.getElem_ofFn,event]
  rw [he,← Measure.map_apply (measurable_blocks (2*half+1)) hs,blocks_measure]
  exact product_median_error half b hb entries q threshold ht hquarter

theorem source_median_error (half b : Nat) (hb : b < 32) (entries : List Update) (q : Key)
    (threshold : ℝ) (ht : 0 < threshold)
    (hquarter : offQueryEnergy (fun point => (frequency point entries : ℝ)) q/
      (((2^b : Nat) : ℝ)*threshold^2) ≤ 1/4)
    (source : PMF (EntropyVector.Words ((2*half+1)*2))) (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram ((2*half+1)*2)).law scale slack) :
    source.toOuterMeasure {words |
      threshold ≤ |(medianQuery half (buildRows (2*half+1) b words entries) q : ℝ)-(frequency q entries : ℝ)|} ≤
      min 1 (scale*ENNReal.ofReal (((8/9 : ℚ)^(2*half+1) : ℚ) : ℝ)+slack) := by
  apply hsource.transfer
  have hs : MeasurableSet {words : EntropyVector.Words ((2*half+1)*2) |
      threshold ≤ |(medianQuery half (buildRows (2*half+1) b words entries) q : ℝ)-(frequency q entries : ℝ)|} :=
    measurableSet_le measurable_const (measurable_wordFunction _)
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs]
  exact median_error half b hb entries q threshold ht hquarter

theorem streaming_source_median_error (half b : Nat) (hb : b < 32) (entries : List Update) (q : Key)
    (threshold : ℝ) (ht : 0 < threshold)
    (hquarter : offQueryEnergy (fun point => (frequency point entries : ℝ)) q/
      (((2^b : Nat) : ℝ)*threshold^2) ≤ 1/4)
    (source : PMF (EntropyVector.Words ((2*half+1)*2))) (scale slack : ENNReal)
    (hsource : LawApproximation source (EntropyVector.seedProgram ((2*half+1)*2)).law scale slack) :
    source.toOuterMeasure {words |
      threshold ≤ |(medianQuery half (runRows (initializeRows (2*half+1) b words) entries) q : ℝ)-
        (frequency q entries : ℝ)|} ≤
      min 1 (scale*ENNReal.ofReal (((8/9 : ℚ)^(2*half+1) : ℚ) : ℝ)+slack) := by
  simp_rw [streaming_eq_buildRows]
  exact source_median_error half b hb entries q threshold ht hquarter source scale slack hsource

end Stochastic.CountSketch
