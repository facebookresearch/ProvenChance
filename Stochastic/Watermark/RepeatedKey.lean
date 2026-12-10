-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.RepeatedContext
public import Stochastic.Watermark.KeyExecution
@[expose] public section

namespace Stochastic.WatermarkRepeatedContext
open MeasureTheory Numeric
open scoped ENNReal

def rawKey {Context : Type*} (context : Context) (key : Context → WatermarkScore.Word) : Float :=
  rawRepeated (key context)

theorem key_eval_law {Context : Type*} (context : Context) :
    (WatermarkDetector.keySource Context).map (fun key => key context) = WatermarkPValue.wordMeasure :=
  Measure.infinitePi_map_eval (fun _ : Context => WatermarkPValue.wordMeasure) context

theorem raw_key_law {Context : Type*} (context : Context) :
    (WatermarkDetector.keySource Context).map (rawKey context) =
      WatermarkPValue.wordMeasure.map rawRepeated := by
  rw [← key_eval_law context,Measure.map_map (Measurable.of_discrete (f := rawRepeated)) (measurable_pi_apply context)]
  rfl

/-- A concrete fixed 64-copy document violates calibration over the same
random-function key law used by the correctly deduplicated detector. -/
theorem key_repeated_context_inflation {Context : Type*} (context : Context) :
    ENNReal.ofReal (1/8 : ℝ) ≤ WatermarkDetector.keySource Context
      {key | IEEE.real (rawKey context key) ≤ (1/2^20 : ℝ)} := by
  have hm : MeasurableSet {word : WatermarkScore.Word | IEEE.real (rawRepeated word) ≤ (1/2^20 : ℝ)} :=
    MeasurableSet.of_discrete
  have h := repeated_context_inflation
  rw [← key_eval_law context,Measure.map_apply (measurable_pi_apply context) hm] at h
  exact h

theorem key_repeated_context_not_calibrated {Context : Type*} (context : Context) :
    ¬ WatermarkDetector.keySource Context {key | IEEE.real (rawKey context key) ≤ (1/2^20 : ℝ)} ≤
      ENNReal.ofReal (1/2^20 : ℝ) := by
  intro h
  have hc := (key_repeated_context_inflation context).trans h
  norm_num at hc

/-- The identical fixed input list is calibrated when the actual prepare/evaluate
pipeline deduplicates its contexts. No conditioning on a favorable key is used. -/
theorem deduplicated_repeated_context {Context : Type*} [DecidableEq Context] (context : Context)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    WatermarkDetector.keySource Context {key | ∃ output,
      WatermarkDetector.evaluateExecuted (List.replicate 64 context) key = some output ∧ IEEE.real output ≤ alpha} ≤
        ENNReal.ofReal alpha := WatermarkDetector.evaluateExecuted_calibrated _ alpha h0 h1

end Stochastic.WatermarkRepeatedContext
