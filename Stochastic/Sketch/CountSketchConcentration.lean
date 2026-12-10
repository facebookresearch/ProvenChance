-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountSketchVariance
public import Stochastic.Statistics.MedianBound
@[expose] public section
namespace Stochastic.CountSketch
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem query_error_bound (b : Nat) (hb : b < 32) (entries : List Update) (q : Key)
    (threshold : ℝ) (ht : 0 < threshold) :
    (EntropyVector.seedProgram 2).law.toMeasure {source |
      threshold ≤ |(query (build b source entries) q : ℝ)-(frequency q entries : ℝ)|} ≤
      ENNReal.ofReal (offQueryEnergy (fun point => (frequency point entries : ℝ)) q/
        (((2^b : Nat) : ℝ)*threshold^2)) := by
  simp_rw [query_error]
  have h := meas_ge_le_variance_div_sq
    (error_L2 b (fun point => (frequency point entries : ℝ)) q) ht
  rw [error_mean b hb,error_variance b hb] at h
  simpa only [sub_zero,div_div] using h

def buildRows (rows b : Nat) (source : EntropyVector.Words (rows*2))
    (entries : List Update) : Vector (Row b) rows :=
  Vector.ofFn fun row => build b (SeededTrials.blockEquiv rows 2 source row) entries

def medianQuery {b : Nat} (half : Nat) (sketches : Vector (Row b) (2*half+1)) (key : Key) : Int :=
  Statistics.median half (fun row => query sketches[row.val] key)

theorem medianQuery_cast {b : Nat} (half : Nat) (sketches : Vector (Row b) (2*half+1)) (key : Key) :
    (medianQuery half sketches key : ℝ)=
      Statistics.median half (fun row => (query sketches[row.val] key : ℝ)) := by
  exact Statistics.median_map (fun value : Int => (value : ℝ))
    (fun _ _ => Int.cast_le.symm) half _

theorem measurable_query (b : Nat) (entries : List Update) (q : Key) :
    Measurable (fun source : EntropyVector.Words 2 => (query (build b source entries) q : ℝ)) := by
  let : Finite (EntropyVector.Words 2) := finite_words 2
  exact measurable_of_finite _

theorem product_median_error (half b : Nat) (hb : b < 32) (entries : List Update) (q : Key)
    (threshold : ℝ) (ht : 0 < threshold)
    (hquarter : offQueryEnergy (fun point => (frequency point entries : ℝ)) q/
      (((2^b : Nat) : ℝ)*threshold^2) ≤ 1/4) :
    (Measure.pi (fun _ : Fin (2*half+1) => (EntropyVector.seedProgram 2).law.toMeasure)) {sources |
      threshold ≤ |Statistics.median half (fun row => (query (build b (sources row) entries) q : ℝ))-
        (frequency q entries : ℝ)|} ≤
      ENNReal.ofReal (((8/9 : ℚ)^(2*half+1) : ℚ) : ℝ) := by
  let Y (row : Fin (2*half+1)) (sources : Fin (2*half+1) → EntropyVector.Words 2) : ℝ :=
    (query (build b (sources row) entries) q : ℝ)
  have hi : iIndepFun Y (Measure.pi (fun _ : Fin (2*half+1) => (EntropyVector.seedProgram 2).law.toMeasure)) := by
    have h := (Program.independent_iid (2*half+1) (EntropyVector.seedProgram 2)).comp
      (fun _ source => (query (build b source entries) q : ℝ)) (fun _ => measurable_query b entries q)
    rw [Program.law_iid_toMeasure] at h
    exact h
  apply (Statistics.median_independent_bound half Y
    (fun row => (measurable_query b entries q).comp (measurable_pi_apply row)) hi
    (frequency q entries : ℝ) threshold ?_).trans
      (ENNReal.ofReal_le_ofReal (Statistics.amplification_rational (2*half+1)))
  intro row
  have hmap := (measurePreserving_eval
    (fun _ : Fin (2*half+1) => (EntropyVector.seedProgram 2).law.toMeasure) row).map_eq
  have hevent : MeasurableSet {source : EntropyVector.Words 2 |
      threshold ≤ |(query (build b source entries) q : ℝ)-(frequency q entries : ℝ)|} := by
    apply measurableSet_le measurable_const
    simpa only [Real.norm_eq_abs] using ((measurable_query b entries q).sub_const (frequency q entries : ℝ)).norm
  have h := congrArg (fun law : Measure (EntropyVector.Words 2) => law {source |
    threshold ≤ |(query (build b source entries) q : ℝ)-(frequency q entries : ℝ)|}) hmap
  rw [Measure.map_apply (measurable_pi_apply row) hevent] at h
  exact h.le.trans ((query_error_bound b hb entries q threshold ht).trans (ENNReal.ofReal_le_ofReal hquarter))

end Stochastic.CountSketch
