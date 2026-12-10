-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.RefinedSource
public import Stochastic.Watermark.Polynomial.Tokens
@[expose] public section

namespace Stochastic.WatermarkPolynomial
open MeasureTheory Numeric
open scoped ENNReal

def evaluateRefinedTokens (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat)
    (source : EntropyVector.Words W) : Option Float :=
  (prepareTokens registry window tokens W m).map
    (fun pair => WatermarkPolynomialIndexed.refinedNative pair.2 source)

def refinedTokensFromSource (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat)
    (reader : USize → IO ByteArray) : IO (Option Float) := do
  match prepareTokens registry window tokens W m with
  | none => return none
  | some pair =>
      let source ← EntropyVector.fromSource reader W
      return some (WatermarkPolynomialIndexed.refinedNative pair.2 source)

def refinedTokensFromSystem (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat) : IO (Option Float) :=
  refinedTokensFromSource registry window tokens W m IO.getRandomBytes

/-- The entire option result is calibrated. Rejected windows, oversize and
empty documents, invalid key sizes and invalid moment orders are not detections. -/
theorem evaluateRefinedTokens_calibrated (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | ∃ output,
      evaluateRefinedTokens registry window tokens W m source = some output ∧ IEEE.real output ≤ alpha} ≤
        ENNReal.ofReal alpha := by
  cases hp : prepareTokens registry window tokens W m with
  | none =>
      have he : {source | ∃ output, evaluateRefinedTokens registry window tokens W m source = some output ∧
          IEEE.real output ≤ alpha} = ∅ := by
        ext source
        simp only [evaluateRefinedTokens,hp,Option.map_none,reduceCtorEq,false_and,exists_false,
          Set.mem_ofPred_eq,Set.mem_empty_iff_false]
      rw [he,measure_empty]
      exact zero_le
  | some pair =>
      have he : {source | ∃ output, evaluateRefinedTokens registry window tokens W m source = some output ∧
          IEEE.real output ≤ alpha} =
          {source | IEEE.real (WatermarkPolynomialIndexed.refinedNative pair.2 source) ≤ alpha} := by
        ext source
        simp only [evaluateRefinedTokens,hp,Option.map_some,Option.some.injEq,exists_eq_left',Set.mem_ofPred_eq]
      rw [he]
      exact WatermarkPolynomialIndexed.refined_calibrated pair.2 alpha h0 h1

end Stochastic.WatermarkPolynomial

namespace Stochastic.WatermarkRegistry
open MeasureTheory
open scoped ENNReal
def Registry.evaluateRefined {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    {n W : Nat} (base : WatermarkPolynomial.KeyPlan Context n W) (source : EntropyVector.Words W) : Option Float :=
  (registry.planFor base).map (fun plan => WatermarkPolynomialIndexed.refinedNative plan source)

/-- A missing registry entry is not a positive detection. The complete option
output is calibrated without conditioning on successful lookup. -/
theorem Registry.evaluateRefined_calibrated {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    {n W : Nat} (base : WatermarkPolynomial.KeyPlan Context n W)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | ∃ output,
      registry.evaluateRefined base source = some output ∧ Numeric.IEEE.real output ≤ alpha} ≤ ENNReal.ofReal alpha := by
  cases hp : registry.planFor base with
  | none =>
      have he : {source | ∃ output, registry.evaluateRefined base source = some output ∧ Numeric.IEEE.real output ≤ alpha} = ∅ := by
        ext source
        simp only [Registry.evaluateRefined,hp,Option.map_none,reduceCtorEq,false_and,exists_false,
          Set.mem_ofPred_eq,Set.mem_empty_iff_false]
      rw [he]
      simp only [MeasureTheory.measure_empty]
      exact zero_le
  | some plan =>
      have he : {source | ∃ output, registry.evaluateRefined base source = some output ∧ Numeric.IEEE.real output ≤ alpha} =
          {source | Numeric.IEEE.real (WatermarkPolynomialIndexed.refinedNative plan source) ≤ alpha} := by
        ext source
        simp only [Registry.evaluateRefined,hp,Option.map_some,Option.some.injEq,exists_eq_left',Set.mem_ofPred_eq]
      rw [he]
      exact WatermarkPolynomialIndexed.refined_calibrated plan alpha h0 h1

end Stochastic.WatermarkRegistry
