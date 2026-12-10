-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.PlanBounds
@[expose] public section

namespace Stochastic.CFTP
open scoped ENNReal

noncomputable def referenceRead (words : Nat) : PMF (Except String ByteArray) :=
  (EntropyVector.seedProgram words).law.map (fun values => .ok (EntropyVector.encode values))

/-- Decode errors remain typed outcomes of the complete source law. -/
def Plan.interpretRead {N L : Nat} (plan : Plan N L) (read : Except String ByteArray) :
    Except String (Option (Fin N) × Nat) := do
  let bytes ← read
  let words ← EntropyVector.decode plan.words bytes
  return plan.fromWords words

@[simp] theorem Plan.interpretRead_encode {N L : Nat} (plan : Plan N L)
    (words : EntropyVector.Words plan.words) :
    plan.interpretRead (.ok (EntropyVector.encode words)) = .ok (plan.fromWords words) := by
  unfold Plan.interpretRead
  change (Except.ok (EntropyVector.encode words)).bind
    (fun bytes => (EntropyVector.decode plan.words bytes).bind (fun values => Except.ok (plan.fromWords values))) = _
  rw [Except.bind,EntropyVector.decode_encode,Except.bind]

@[simp] theorem Plan.interpretRead_error {N L : Nat} (plan : Plan N L) (reason : String) :
    plan.interpretRead (.error reason) = .error reason := rfl

def Plan.readOutput {N L : Nat} (plan : Plan N L) (read : Except String ByteArray) :
    Except String (Option (Fin N)) := (plan.interpretRead read).map Prod.fst

@[simp] theorem Plan.readOutput_encode {N L : Nat} (plan : Plan N L)
    (words : EntropyVector.Words plan.words) :
    plan.readOutput (.ok (EntropyVector.encode words)) = .ok (plan.fromWords words).1 := by
  rw [Plan.readOutput,plan.interpretRead_encode]
  rfl

def Plan.fromWholeSource {N L : Nat} (plan : Plan N L) (reader : USize → IO ByteArray) :
    IO (Option (Fin N) × Nat) := do
  let words ← EntropyVector.fromSource reader plan.words
  return plan.fromWords words

/-- Profile rejection is completed before calling any entropy reader. -/
def fromCheckedSource {N L : Nat} (choices : Vector ℚ L) (images : Vector (StateMap N) L)
    (initial : Vector ℚ N) (fuel budget : Nat) (reader : USize → IO ByteArray) :
    IO (Option ((Option (Fin N) × Nat) × BitProgram.Buffer)) := do
  match prepare choices images initial fuel budget with
  | none => return none
  | some plan => return some (← plan.fromSource reader)

theorem Plan.reference_read_approximation {N L : Nat} (plan : Plan N L) :
    LawApproximation ((referenceRead plan.words).map plan.readOutput)
      ((plan.initial.pmf.map some).map Except.ok) 1 (ENNReal.ofReal (plan.errorBound : ℝ)) := by
  have h := plan.fromWords_approximation.map (Except.ok (ε := String))
  rw [referenceRead,PMF.map_comp]
  have he : plan.readOutput ∘ (fun words => (Except.ok (EntropyVector.encode words) : Except String ByteArray)) =
      (Except.ok (ε := String)) ∘ (fun words => (plan.fromWords words).1) := by
    funext words
    simp only [Function.comp_def,plan.readOutput_encode]
  rw [he,← PMF.map_comp]
  exact h

theorem Plan.actual_read_approximation {N L : Nat} (plan : Plan N L)
    (actual : PMF (Except String ByteArray)) (scale slack : ENNReal)
    (source : LawApproximation actual (referenceRead plan.words) scale slack) :
    LawApproximation (actual.map plan.readOutput) ((plan.initial.pmf.map some).map Except.ok) scale
      (slack+scale*ENNReal.ofReal (plan.errorBound : ℝ)) := by
  have h := (source.map plan.readOutput).trans plan.reference_read_approximation
  simpa only [mul_one] using h

end Stochastic.CFTP
