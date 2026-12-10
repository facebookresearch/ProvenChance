-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.Source
public import Stochastic.Watermark.RegistryExecution
@[expose] public section

namespace Stochastic.WatermarkPolynomial
open MeasureTheory Numeric
open scoped ENNReal

/-- The registry is fixed before the key is sampled and shared by the writer
and every detector call. Full token contexts determine the key-evaluation
points. An unregistered context is rejected before any key-byte read. -/
def prepareTokens (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat) :
    Option (Sigma (fun n => WatermarkPolynomialIndexed.Plan WatermarkDetector.Context n W)) :=
  if window ≤ 128 ∧ tokens.length ≤ 4096 then
    (prepare (WatermarkDetector.contexts window tokens) W m).bind
      (fun pair => (registry.planFor pair.2).map (fun plan => ⟨pair.1, plan⟩))
  else none

def evaluateTokens (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat)
    (source : EntropyVector.Words W) : Option Float :=
  (prepareTokens registry window tokens W m).map
    (fun pair => WatermarkPolynomialIndexed.native pair.2 source)

def tokensFromSource (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat)
    (reader : USize → IO ByteArray) : IO (Option Float) := do
  match prepareTokens registry window tokens W m with
  | none => return none
  | some pair =>
      let source ← EntropyVector.fromSource reader W
      return some (WatermarkPolynomialIndexed.native pair.2 source)

/-- Fresh-key calibration experiments. Detection of an existing watermark
uses `evaluateTokens` or `tokensFromSource` with the writer's original key. -/
def tokensFromSystem (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat) : IO (Option Float) :=
  tokensFromSource registry window tokens W m IO.getRandomBytes

/-- The entire option result is calibrated. Rejected windows, oversize and
empty documents, invalid key sizes and invalid moment orders are not detections. -/
theorem evaluateTokens_calibrated (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | ∃ output,
      evaluateTokens registry window tokens W m source = some output ∧ IEEE.real output ≤ alpha} ≤
        ENNReal.ofReal alpha := by
  cases hp : prepareTokens registry window tokens W m with
  | none =>
      have he : {source | ∃ output, evaluateTokens registry window tokens W m source = some output ∧
          IEEE.real output ≤ alpha} = ∅ := by
        ext source
        simp only [evaluateTokens,hp,Option.map_none,reduceCtorEq,false_and,exists_false,
          Set.mem_ofPred_eq,Set.mem_empty_iff_false]
      rw [he,measure_empty]
      exact zero_le
  | some pair =>
      have he : {source | ∃ output, evaluateTokens registry window tokens W m source = some output ∧
          IEEE.real output ≤ alpha} =
          {source | IEEE.real (WatermarkPolynomialIndexed.native pair.2 source) ≤ alpha} := by
        ext source
        simp only [evaluateTokens,hp,Option.map_some,Option.some.injEq,exists_eq_left',Set.mem_ofPred_eq]
      rw [he]
      exact WatermarkPolynomialIndexed.calibrated pair.2 alpha h0 h1

end Stochastic.WatermarkPolynomial
