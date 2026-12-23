-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.Tokens
@[expose] public section

namespace Stochastic.WatermarkPolynomial.Erasure
open MeasureTheory Numeric
open scoped ENNReal

/-- Unknown contexts are erasures. Selection depends on the fixed registry
and the given text, and is completed before any polynomial key is read. -/
def registered (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (inputs : List WatermarkDetector.Context) : List WatermarkDetector.Context :=
  inputs.filter (fun context => (registry.lookup context).isSome)

theorem registered_lookup (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (inputs : List WatermarkDetector.Context) (context : WatermarkDetector.Context)
    (present : context ∈ registered registry inputs) : (registry.lookup context).isSome :=
  (List.mem_filter.mp present).2

private theorem detector_prepare_mem {Context : Type*} [DecidableEq Context]
    (inputs : List Context) (pair : Sigma (WatermarkDetector.Plan Context))
    (prepared : WatermarkDetector.prepare inputs = some pair) (i : Fin (pair.1 + 1)) :
    pair.2.at i ∈ inputs := by
  unfold WatermarkDetector.prepare at prepared
  split at prepared
  · dsimp only at prepared
    split at prepared
    · cases prepared
      exact List.mem_dedup.mp (List.get_mem _ _)
    · contradiction
  · contradiction

private theorem polynomial_prepare_mem {Context : Type*} [DecidableEq Context]
    (inputs : List Context) (W m : Nat)
    (pair : Sigma (fun n => WatermarkPolynomial.KeyPlan Context n W))
    (prepared : WatermarkPolynomial.prepare inputs W m = some pair) (i : Fin (pair.1 + 1)) :
    pair.2.document.at i ∈ inputs := by
  unfold WatermarkPolynomial.prepare at prepared
  split_ifs at prepared with valid
  · cases base : WatermarkDetector.prepare inputs with
    | none => simp only [base, Option.map_none, reduceCtorEq] at prepared
    | some document =>
      simp only [base, Option.map_some] at prepared
      cases prepared
      exact detector_prepare_mem inputs document base i

/-- Filtering cannot cause a later registry rejection: every retained
distinct context has its original collision-free registry identifier. -/
theorem retained_plan_complete (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (inputs : List WatermarkDetector.Context) (W m : Nat)
    (pair : Sigma (fun n => WatermarkPolynomial.KeyPlan WatermarkDetector.Context n W))
    (prepared : WatermarkPolynomial.prepare (registered registry inputs) W m = some pair) :
    ∃ plan, registry.planFor pair.2 = some plan := by
  have known : ∀ i : Fin (pair.1 + 1), (registry.lookup (pair.2.document.at i)).isSome := by
    intro i
    exact registered_lookup registry inputs _
      (polynomial_prepare_mem (registered registry inputs) W m pair prepared i)
  have identifiers : ∃ ids, registry.identifiers pair.2.document = some ids := by
    unfold WatermarkRegistry.Registry.identifiers
    rw [dite_eq_left known]
    exact ⟨_, rfl⟩
  obtain ⟨ids, hids⟩ := identifiers
  unfold WatermarkRegistry.Registry.planFor
  split
  · rename_i missing
    rw [hids] at missing
    contradiction
  · exact ⟨_, rfl⟩

structure Prepared (W : Nat) where
  registeredCount : Nat
  distinctCount : Nat
  erasedCount : Nat
  detection : Option (Sigma (fun n => WatermarkPolynomialIndexed.Plan WatermarkDetector.Context n W))

structure Report where
  pvalue : Option Float
  registeredCount : Nat
  distinctCount : Nat
  erasedCount : Nat

def prepareTokens (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat) : Option (Prepared W) :=
  if window ≤ 128 ∧ tokens.length ≤ 4096 ∧ 0 < W ∧ W ≤ 16 ∧ 0 < m ∧ m ≤ W then
    let inputs := WatermarkDetector.contexts window tokens
    let kept := registered registry inputs
    some {
      registeredCount := kept.length
      distinctCount := kept.dedup.length
      erasedCount := inputs.length - kept.length
      detection := (WatermarkPolynomial.prepare kept W m).bind
        (fun pair => (registry.planFor pair.2).map (fun plan => ⟨pair.1, plan⟩))
    }
  else none

def Prepared.evaluate {W : Nat} (prepared : Prepared W) (source : EntropyVector.Words W) : Report :=
  { pvalue := prepared.detection.map (fun pair => WatermarkPolynomialIndexed.native pair.2 source),
    registeredCount := prepared.registeredCount, distinctCount := prepared.distinctCount,
    erasedCount := prepared.erasedCount }

def evaluateTokens (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat) (source : EntropyVector.Words W) : Option Report :=
  (prepareTokens registry window tokens W m).map (fun prepared => prepared.evaluate source)

def tokensFromSource (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat) (reader : USize → IO ByteArray) : IO (Option Report) := do
  match prepareTokens registry window tokens W m with
  | none => return none
  | some prepared =>
      match prepared.detection with
      | none => return some {
          pvalue := none
          registeredCount := prepared.registeredCount
          distinctCount := prepared.distinctCount
          erasedCount := prepared.erasedCount
        }
      | some pair =>
          let source ← EntropyVector.fromSource reader W
          return some {
            pvalue := some (WatermarkPolynomialIndexed.native pair.2 source)
            registeredCount := prepared.registeredCount
            distinctCount := prepared.distinctCount
            erasedCount := prepared.erasedCount
          }

/-- Every fixed text is calibrated over the declared fresh-key ensemble,
including texts with erased contexts. A no-evidence report is not detection.
This does not assert a bound for arbitrary text chosen after seeing a key. -/
theorem evaluateTokens_calibrated (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (W m : Nat)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure {source | ∃ report output,
      evaluateTokens registry window tokens W m source = some report ∧
        report.pvalue = some output ∧ IEEE.real output ≤ alpha} ≤ ENNReal.ofReal alpha := by
  cases prepared : prepareTokens registry window tokens W m with
  | none =>
    have empty : {source | ∃ report output,
        evaluateTokens registry window tokens W m source = some report ∧
          report.pvalue = some output ∧ IEEE.real output ≤ alpha} = ∅ := by
      ext source
      simp [evaluateTokens, prepared]
    rw [empty, measure_empty]
    exact zero_le
  | some plan =>
    cases detection : plan.detection with
    | none =>
      have empty : {source | ∃ report output,
          evaluateTokens registry window tokens W m source = some report ∧
            report.pvalue = some output ∧ IEEE.real output ≤ alpha} = ∅ := by
        ext source
        simp [evaluateTokens, prepared, Prepared.evaluate, detection]
      rw [empty, measure_empty]
      exact zero_le
    | some pair =>
      have event : {source | ∃ report output,
          evaluateTokens registry window tokens W m source = some report ∧
            report.pvalue = some output ∧ IEEE.real output ≤ alpha} =
          {source | IEEE.real (WatermarkPolynomialIndexed.native pair.2 source) ≤ alpha} := by
        ext source
        simp [evaluateTokens, prepared, Prepared.evaluate, detection]
      rw [event]
      exact WatermarkPolynomialIndexed.calibrated pair.2 alpha h0 h1

end Stochastic.WatermarkPolynomial.Erasure
