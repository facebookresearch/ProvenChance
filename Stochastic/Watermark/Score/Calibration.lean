-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.PValue
@[expose] public section

namespace Stochastic.WatermarkScoreCalibration
open MeasureTheory
open scoped ENNReal

/-- Any proved lower-score implementation and proved outward p-value adapter
inherit calibration from the actual uniform-ticket/Gamma law. -/
theorem calibrated {n : Nat}
    (score : (Fin (n+1) → WatermarkScore.Word) → ℚ)
    (output : (Fin (n+1) → WatermarkScore.Word) → Float)
    (hcoupled : ∀ᵐ tape ∂IntegerGammaSum.uniformSource,
      (score (fun i : Fin (n+1) => WatermarkPValue.quantize tape i.val) : ℝ) ≤ WatermarkPValue.idealScore n tape)
    (hconservative : ∀ words, IntegerGammaCalibration.tail n (score words) ≤ Numeric.IEEE.real (output words))
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    WatermarkPValue.wordSource {words | Numeric.IEEE.real (output (fun i : Fin (n+1) => words i.val)) ≤ alpha} ≤
      ENNReal.ofReal alpha := by
  let event : Set (Nat → WatermarkScore.Word) :=
    {words | Numeric.IEEE.real (output (fun i : Fin (n+1) => words i.val)) ≤ alpha}
  have hm : MeasurableSet event := by
    have hp : Measurable output := Measurable.of_discrete
    have hr : Measurable Numeric.IEEE.real := Measurable.of_discrete
    exact measurableSet_le (hr.comp (hp.comp (by fun_prop))) measurable_const
  rw [← WatermarkPValue.quantize_law,Measure.map_apply WatermarkPValue.measurable_quantize hm]
  have he : IntegerGammaSum.uniformSource
      {tape | IntegerGammaCalibration.tail n (WatermarkPValue.idealScore n tape) ≤ alpha} = ENNReal.ofReal alpha := by
    have hlaw : IntegerGammaSum.uniformSource.map (WatermarkPValue.idealScore n) = IntegerGammaCalibration.measure n :=
      IntegerGammaSum.uniform_score_sum_law n
    rw [← IntegerGammaCalibration.tail_calibrated n alpha h0 h1,← hlaw]
    rw [Measure.map_apply (WatermarkPValue.measurable_idealScore n)
      (measurableSet_le (IntegerGammaCalibration.measurable_tail n) measurable_const)]
    rfl
  apply le_trans (measure_mono_ae ?_) he.le
  filter_upwards [hcoupled] with tape hs
  intro ht
  change Numeric.IEEE.real (output (fun i : Fin (n+1) => WatermarkPValue.quantize tape i.val)) ≤ alpha at ht
  have hm : IntegerGammaCalibration.tail n (WatermarkPValue.idealScore n tape) ≤
      IntegerGammaCalibration.tail n (score (fun i : Fin (n+1) => WatermarkPValue.quantize tape i.val)) :=
    measureReal_mono (fun _ h => hs.trans_lt h)
  exact hm.trans ((hconservative _).trans ht)

end Stochastic.WatermarkScoreCalibration
