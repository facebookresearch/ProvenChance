-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Calibration
public import Stochastic.Watermark.Entropy
public import Stochastic.Watermark.Context
@[expose] public section

namespace Stochastic.WatermarkEntropy
open MeasureTheory
open scoped ENNReal

theorem word_program_law (n : Nat) :
    (wordProgram n).law.toMeasure = Measure.infinitePi (fun _ : Fin n => WatermarkPValue.wordMeasure) := by
  rw [wordProgram,Program.law_iid_toMeasure,Measure.infinitePi_eq_pi]
  simp only [Program.law_uniform,WatermarkPValue.wordMeasure]

theorem word_program_calibrated {n : Nat} (plan : WatermarkPValue.Plan n)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (wordProgram (n+1)).law.toOuterMeasure
      {words | Numeric.IEEE.real (WatermarkBoundedKernel.native plan words) ≤ alpha} ≤ ENNReal.ofReal alpha := by
  let event := {words : Words (n+1) | Numeric.IEEE.real (WatermarkBoundedKernel.native plan words) ≤ alpha}
  have hm : MeasurableSet event := MeasurableSet.of_discrete
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hm,word_program_law]
  rw [← WatermarkDetector.prefix_law n,Measure.map_apply (by fun_prop) hm]
  exact WatermarkBoundedKernel.calibrated plan alpha h0 h1

/-- The exact byte contract and executable codec discharge the entire joint
source law required by the actual conservative binary64 detector. -/
theorem byte_program_calibrated {n : Nat} (plan : WatermarkPValue.Plan n)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (byteProgram (n+1)).law.toOuterMeasure
      {bytes | Numeric.IEEE.real (WatermarkBoundedKernel.native plan (wordEquiv (n+1) bytes)) ≤ alpha} ≤
        ENNReal.ofReal alpha := by
  have h := word_program_calibrated plan alpha h0 h1
  rw [← uniform_word_law (n+1),PMF.toOuterMeasure_map_apply] at h
  exact h

/-- Quantified nonideal joint source laws transfer through the same actual
codec and detector; no independent-byte claim is inferred from marginals. -/
theorem actual_byte_calibrated {n : Nat} (plan : WatermarkPValue.Plan n)
    (actual : PMF (Bytes (n+1))) (scale slack : ENNReal)
    (source : LawApproximation actual (byteProgram (n+1)).law scale slack)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    actual.toOuterMeasure
      {bytes | Numeric.IEEE.real (WatermarkBoundedKernel.native plan (wordEquiv (n+1) bytes)) ≤ alpha} ≤
        min 1 (scale*ENNReal.ofReal alpha+slack) :=
  source.transfer _ (byte_program_calibrated plan alpha h0 h1)

end Stochastic.WatermarkEntropy
