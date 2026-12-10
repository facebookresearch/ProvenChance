-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Detector
public import Stochastic.Watermark.EntropyCalibration
@[expose] public section

namespace Stochastic.WatermarkDetector
open MeasureTheory Numeric
open scoped ENNReal

/-- The complete reader outcome is decoded by the same codec and scored by
the executed conservative kernel. Errors stay outside the positive event. -/
def Plan.interpretRead {Context : Type*} {n : Nat} (plan : Plan Context n)
    (read : Except String ByteArray) : Except String Float := do
  let bytes ← read
  let words ← WatermarkEntropy.decode (n+1) bytes
  return WatermarkBoundedKernel.native plan.pvaluePlan words

@[simp] theorem Plan.interpretRead_encode {Context : Type*} {n : Nat} (plan : Plan Context n)
    (words : WatermarkEntropy.Words (n+1)) :
    plan.interpretRead (.ok (WatermarkEntropy.encode words)) =
      .ok (WatermarkBoundedKernel.native plan.pvaluePlan words) := by
  unfold Plan.interpretRead
  change (Except.ok (WatermarkEntropy.encode words)).bind
    (fun bytes => (WatermarkEntropy.decode (n+1) bytes).bind
      (fun values => Except.ok (WatermarkBoundedKernel.native plan.pvaluePlan values))) = _
  rw [Except.bind,WatermarkEntropy.decode_encode,Except.bind]

@[simp] theorem Plan.interpretRead_error {Context : Type*} {n : Nat} (plan : Plan Context n)
    (reason : String) : plan.interpretRead (.error reason) = .error reason := rfl

noncomputable def referenceRead (count : Nat) : PMF (Except String ByteArray) :=
  (WatermarkEntropy.wordProgram count).law.map (fun words => .ok (WatermarkEntropy.encode words))

theorem Plan.read_calibrated {Context : Type*} {n : Nat} (plan : Plan Context n)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (referenceRead (n+1)).toOuterMeasure {read | ∃ output,
      plan.interpretRead read = .ok output ∧ IEEE.real output ≤ alpha} ≤ ENNReal.ofReal alpha := by
  rw [referenceRead,PMF.toOuterMeasure_map_apply]
  have he : (fun words => (.ok (WatermarkEntropy.encode words) : Except String ByteArray)) ⁻¹'
      {read | ∃ output, plan.interpretRead read = .ok output ∧ IEEE.real output ≤ alpha} =
      {words | IEEE.real (WatermarkBoundedKernel.native plan.pvaluePlan words) ≤ alpha} := by
    ext words
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,Plan.interpretRead_encode,
      Except.ok.injEq,exists_eq_left']
  rw [he]
  exact WatermarkEntropy.word_program_calibrated plan.pvaluePlan alpha h0 h1

/-- A source distribution may assign mass to errors or malformed byte arrays.
Its typed all-event defect transfers through the complete executable reader. -/
theorem Plan.actual_read_calibrated {Context : Type*} {n : Nat} (plan : Plan Context n)
    (actual : PMF (Except String ByteArray)) (scale slack : ENNReal)
    (source : LawApproximation actual (referenceRead (n+1)) scale slack)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    actual.toOuterMeasure {read | ∃ output,
      plan.interpretRead read = .ok output ∧ IEEE.real output ≤ alpha} ≤
        min 1 (scale*ENNReal.ofReal alpha+slack) :=
  source.transfer _ (plan.read_calibrated alpha h0 h1)

end Stochastic.WatermarkDetector
