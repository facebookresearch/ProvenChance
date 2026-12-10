-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.Execution
@[expose] public section

namespace Stochastic.WatermarkPolynomial
open MeasureTheory Numeric
open scoped ENNReal

/-- Complete source outcomes retain reader errors and malformed-length errors. -/
def KeyPlan.interpretRead {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (read : Except String ByteArray) : Except String Float := do
  let bytes ← read
  let words ← EntropyVector.decode W bytes
  return plan.native words

@[simp] theorem KeyPlan.interpretRead_encode {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (words : EntropyVector.Words W) :
    plan.interpretRead (.ok (EntropyVector.encode words)) = .ok (plan.native words) := by
  unfold KeyPlan.interpretRead
  change (Except.ok (EntropyVector.encode words)).bind
    (fun bytes => (EntropyVector.decode W bytes).bind (fun values => Except.ok (plan.native values))) = _
  rw [Except.bind,EntropyVector.decode_encode,Except.bind]

@[simp] theorem KeyPlan.interpretRead_error {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (reason : String) : plan.interpretRead (.error reason) = .error reason := rfl

/-- The reference consists of complete uniform byte outcomes encoded by the
proved codec. It is a generative PMF, not an assertion about a physical reader. -/
noncomputable def referenceRead (W : Nat) : PMF (Except String ByteArray) :=
  (EntropyVector.byteProgram W).law.map (fun bytes => .ok (EntropyVector.encode (EntropyVector.wordEquiv W bytes)))

theorem KeyPlan.byte_calibrated {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.byteProgram W).law.toOuterMeasure
      {bytes | IEEE.real (plan.native (EntropyVector.wordEquiv W bytes)) ≤ alpha} ≤ ENNReal.ofReal alpha := by
  have h := plan.calibrated alpha h0 h1
  rw [← EntropyVector.uniform_seed_law W,PMF.toOuterMeasure_map_apply] at h
  exact h

/-- Calibration includes all source outcomes; a failed read is not turned into
a conditional success law or a falsely significant p-value. -/
theorem KeyPlan.read_calibrated {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (referenceRead W).toOuterMeasure {read | ∃ output,
      plan.interpretRead read = .ok output ∧ IEEE.real output ≤ alpha} ≤ ENNReal.ofReal alpha := by
  rw [referenceRead,PMF.toOuterMeasure_map_apply]
  have he : (fun bytes => (.ok (EntropyVector.encode (EntropyVector.wordEquiv W bytes)) : Except String ByteArray)) ⁻¹'
      {read | ∃ output, plan.interpretRead read = .ok output ∧ IEEE.real output ≤ alpha} =
      {bytes | IEEE.real (plan.native (EntropyVector.wordEquiv W bytes)) ≤ alpha} := by
    ext bytes
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,KeyPlan.interpretRead_encode,Except.ok.injEq,exists_eq_left']
  rw [he]
  exact plan.byte_calibrated alpha h0 h1

/-- Quantified nonideal sources may contain errors and arbitrary malformed
arrays. The all-event contract transfers through the complete executable decoder. -/
theorem KeyPlan.actual_read_calibrated {Context : Type*} {n W : Nat} (plan : KeyPlan Context n W)
    (actual : PMF (Except String ByteArray)) (scale slack : ENNReal)
    (source : LawApproximation actual (referenceRead W) scale slack)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    actual.toOuterMeasure {read | ∃ output,
      plan.interpretRead read = .ok output ∧ IEEE.real output ≤ alpha} ≤
        min 1 (scale*ENNReal.ofReal alpha+slack) :=
  source.transfer _ (plan.read_calibrated alpha h0 h1)

end Stochastic.WatermarkPolynomial
