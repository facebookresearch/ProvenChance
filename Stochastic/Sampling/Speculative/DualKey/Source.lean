-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.DualKey.JointLaw
@[expose] public section

namespace Stochastic.Speculative
open scoped ENNReal

def Plan.interpretDualRead {M : Nat} (plan : Plan M) (read : Except String ByteArray) :
    Except String (Option (Outcome M) × Nat) := do
  let bytes ← read
  let source ← EntropyVector.decode (2*plan.words) bytes
  return plan.runDualWords source

@[simp] theorem Plan.interpretDualRead_encode {M : Nat} (plan : Plan M)
    (source : EntropyVector.Words (2*plan.words)) :
    plan.interpretDualRead (.ok (EntropyVector.encode source))=.ok (plan.runDualWords source) := by
  unfold Plan.interpretDualRead
  change (Except.ok (EntropyVector.encode source)).bind
    (fun bytes => (EntropyVector.decode (2*plan.words) bytes).bind (fun values => Except.ok (plan.runDualWords values))) = _
  rw [Except.bind,EntropyVector.decode_encode,Except.bind]

@[simp] theorem Plan.interpretDualRead_error {M : Nat} (plan : Plan M) (reason : String) :
    plan.interpretDualRead (.error reason)=.error reason := rfl

def Plan.dualReadOutput {M : Nat} (plan : Plan M) (read : Except String ByteArray) :
    Except String (Option (Fin M)) :=
  (plan.interpretDualRead read).map (fun result => result.1.map Outcome.output)

theorem Plan.dual_reference_read_approx {M : Nat} (plan : Plan M) :
    LawApproximation ((referenceRead (2*plan.words)).map plan.dualReadOutput)
      ((plan.pair.target.pmf.map some).map Except.ok) 1
      (ENNReal.ofReal (budgetError M plan.fuel:ℝ)) := by
  have h := plan.runDualWords_output_approx.map (Except.ok (ε := String))
  rw [referenceRead,PMF.map_comp]
  have he : plan.dualReadOutput ∘ (fun source => (Except.ok (EntropyVector.encode source):Except String ByteArray))=
      (Except.ok (ε := String)) ∘ (fun source => (plan.runDualWords source).1.map Outcome.output) := by
    funext source
    simp only [Function.comp_def,Plan.dualReadOutput,plan.interpretDualRead_encode,Except.map]
  rw [he,← PMF.map_comp]
  exact h

/-- Actual source errors and nonuniformity are part of the whole-reader law.
Its defect composes once with the finite DDG budget error. -/
theorem Plan.dual_actual_read_approx {M : Nat} (plan : Plan M) (actual : PMF (Except String ByteArray))
    (scale slack : ENNReal) (source : LawApproximation actual (referenceRead (2*plan.words)) scale slack) :
    LawApproximation (actual.map plan.dualReadOutput) ((plan.pair.target.pmf.map some).map Except.ok) scale
      (slack+scale*ENNReal.ofReal (budgetError M plan.fuel:ℝ)) := by
  have h := (source.map plan.dualReadOutput).trans plan.dual_reference_read_approx
  simpa only [mul_one] using h

/-- Stored Float/resource inputs are checked before the single complete read.
The target remains the exact normalization of the admitted stored values. -/
def floatFromDualWholeSource {M : Nat} (target draft : Vector Float M) (fuel : Nat)
    (reader : USize → IO ByteArray) : IO (Option (Option (Outcome M) × Nat)) := do
  match prepareFloat target draft fuel with
  | none => return none
  | some plan => return some (← plan.toPlan.fromDualWholeSource reader)

end Stochastic.Speculative
