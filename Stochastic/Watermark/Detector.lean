-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Context
public import Stochastic.Watermark.Calibration
public import Stochastic.Watermark.Entropy
@[expose] public section

namespace Stochastic.WatermarkDetector
open MeasureTheory
open scoped ENNReal

def Plan.wordVector {Context : Type*} {n : Nat} (plan : Plan Context n)
    (key : Context → WatermarkScore.Word) : Vector WatermarkScore.Word (n+1) :=
  Vector.ofFn (plan.words key)

/-- Each distinct key reply is materialized once before scoring and rounding. -/
def Plan.executed {Context : Type*} {n : Nat} (plan : Plan Context n)
    (key : Context → WatermarkScore.Word) : Float :=
  let replies := plan.wordVector key
  WatermarkBoundedKernel.native plan.pvaluePlan (fun i : Fin (n+1) => replies[i.val])

theorem Plan.executed_correct {Context : Type*} {n : Nat} (plan : Plan Context n)
    (key : Context → WatermarkScore.Word) :
    plan.executed key = WatermarkBoundedKernel.native plan.pvaluePlan (plan.words key) := by
  simp only [Plan.executed,Plan.wordVector,Vector.getElem_ofFn]

theorem Plan.executed_finite {Context : Type*} {n : Nat} (plan : Plan Context n)
    (key : Context → WatermarkScore.Word) : (plan.executed key).isFinite = true := by
  rw [plan.executed_correct]
  exact WatermarkBoundedKernel.native_finite _ _

@[fun_prop] theorem Plan.measurable_executed {Context : Type*} {n : Nat} (plan : Plan Context n) :
    Measurable plan.executed := by
  have he : plan.executed = WatermarkBoundedKernel.native plan.pvaluePlan ∘ plan.words := by
    funext key
    exact plan.executed_correct key
  rw [he]
  exact Measurable.of_discrete.comp plan.measurable_words

theorem Plan.executed_law {Context : Type*} {n : Nat} (plan : Plan Context n) :
    (keySource Context).map plan.executed = WatermarkPValue.wordSource.map
      (fun words => WatermarkBoundedKernel.native plan.pvaluePlan (fun i : Fin (n+1) => words i.val)) := by
  have h := congrArg (fun measure => measure.map (WatermarkBoundedKernel.native plan.pvaluePlan))
    (plan.words_law.trans (prefix_law n).symm)
  rw [Measure.map_map (Measurable.of_discrete) plan.measurable_words,
    Measure.map_map (Measurable.of_discrete) (by fun_prop)] at h
  have he : plan.executed = WatermarkBoundedKernel.native plan.pvaluePlan ∘ plan.words := by
    funext key
    exact plan.executed_correct key
  rw [he]
  exact h

theorem Plan.executed_calibrated {Context : Type*} {n : Nat} (plan : Plan Context n)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    keySource Context {key | Numeric.IEEE.real (plan.executed key) ≤ alpha} ≤ ENNReal.ofReal alpha := by
  have hset : MeasurableSet {output : Float | Numeric.IEEE.real output ≤ alpha} :=
    measurableSet_le (Measurable.of_discrete) measurable_const
  calc
    _ = ((keySource Context).map plan.executed) {output | Numeric.IEEE.real output ≤ alpha} :=
      (Measure.map_apply plan.measurable_executed hset).symm
    _ = (WatermarkPValue.wordSource.map (fun words => WatermarkBoundedKernel.native plan.pvaluePlan
        (fun i : Fin (n+1) => words i.val))) {output | Numeric.IEEE.real output ≤ alpha} := by
      rw [plan.executed_law]
    _ ≤ ENNReal.ofReal alpha := by
      rw [Measure.map_apply (by fun_prop) hset]
      exact WatermarkBoundedKernel.calibrated plan.pvaluePlan alpha h0 h1

def evaluateExecuted {Context : Type*} [DecidableEq Context] (inputs : List Context)
    (key : Context → WatermarkScore.Word) : Option Float :=
  (prepare inputs).map (fun pair => pair.2.executed key)

/-- Rejected or empty plans produce no positive detection. The acceptance event
retains this option result rather than conditioning on successful evaluation. -/
theorem evaluateExecuted_calibrated {Context : Type*} [DecidableEq Context] (inputs : List Context)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    keySource Context {key | ∃ output, evaluateExecuted inputs key = some output ∧ Numeric.IEEE.real output ≤ alpha} ≤
      ENNReal.ofReal alpha := by
  cases hp : prepare inputs with
  | none =>
      have he : {key | ∃ output, evaluateExecuted inputs key = some output ∧ Numeric.IEEE.real output ≤ alpha} = ∅ := by
        ext key
        simp only [evaluateExecuted,hp,Option.map_none,reduceCtorEq,false_and,exists_false,Set.mem_ofPred_eq,Set.mem_empty_iff_false]
      rw [he,measure_empty]
      exact bot_le
  | some pair =>
      obtain ⟨n,plan⟩ := pair
      have he : {key | ∃ output, evaluateExecuted inputs key = some output ∧ Numeric.IEEE.real output ≤ alpha} =
          {key | Numeric.IEEE.real (plan.executed key) ≤ alpha} := by
        ext key
        simp only [evaluateExecuted,hp,Option.map_some,Option.some.injEq,exists_eq_left',Set.mem_ofPred_eq]
      rw [he]
      exact plan.executed_calibrated alpha h0 h1

/-- A bounded exact token-context adapter validates both limits before constructing histories. -/
def evaluateTokens (window : Nat) (tokens : List UInt32)
    (key : Context → WatermarkScore.Word) : Option Float :=
  if window ≤ 128 ∧ tokens.length ≤ 4096 then evaluateExecuted (contexts window tokens) key else none

theorem evaluateTokens_calibrated (window : Nat) (tokens : List UInt32)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    keySource Context {key | ∃ output, evaluateTokens window tokens key = some output ∧
      Numeric.IEEE.real output ≤ alpha} ≤ ENNReal.ofReal alpha := by
  unfold evaluateTokens
  split_ifs
  · exact evaluateExecuted_calibrated _ alpha h0 h1
  · simp only [false_and,exists_false,Set.ofPred_false,measure_empty]
    exact zero_le

/-- Fixed documents may share contexts and the same random key. The family-wise
bound follows from individual calibration without document independence. -/
theorem documents_calibrated {Context : Type*} [DecidableEq Context] (m : Nat)
    (documents : Fin m → List Context) (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    keySource Context {key | ∃ i : Fin m, ∃ output,
      evaluateExecuted (documents i) key = some output ∧ Numeric.IEEE.real output ≤ alpha} ≤
      (m : ENNReal)*ENNReal.ofReal alpha := by
  let events := fun i : Fin m => {key | ∃ output,
    evaluateExecuted (documents i) key = some output ∧ Numeric.IEEE.real output ≤ alpha}
  have he : {key | ∃ i : Fin m, ∃ output,
      evaluateExecuted (documents i) key = some output ∧ Numeric.IEEE.real output ≤ alpha} = ⋃ i, events i := by
    ext key
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,events]
  rw [he]
  calc
    _ ≤ ∑ i, keySource Context (events i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin m, ENNReal.ofReal alpha := Finset.sum_le_sum
      (fun i _ => evaluateExecuted_calibrated (documents i) alpha h0 h1)
    _ = (m : ENNReal)*ENNReal.ofReal alpha := by simp

/-- A checked plan consumes one complete four-byte word per distinct context.
Malformed lengths and reader failures remain IO errors. -/
def Plan.fromSource {Context : Type*} {n : Nat} (plan : Plan Context n)
    (readBytes : USize → IO ByteArray) : IO Float := do
  let words ← WatermarkEntropy.fromSource readBytes (n+1)
  let replies := Vector.ofFn words
  return WatermarkBoundedKernel.native plan.pvaluePlan (fun i : Fin (n+1) => replies[i.val])

def Plan.fromSystem {Context : Type*} {n : Nat} (plan : Plan Context n) : IO Float :=
  plan.fromSource IO.getRandomBytes

end Stochastic.WatermarkDetector
