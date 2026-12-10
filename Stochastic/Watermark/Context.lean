-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.PValue
public import Mathlib.Data.List.Dedup
public import Mathlib.Probability.Independence.InfinitePi
@[expose] public section

namespace Stochastic.WatermarkDetector
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Context inputs retain every token and the current token. Equality is exact;
no unproved hash-collision assumption is used for deduplication. -/
structure Context where
  previousMostRecentFirst : List UInt32
  token : UInt32
  deriving DecidableEq,Repr

/-- A bounded context history is updated once per token. -/
def contexts (window : Nat) (tokens : List UInt32) : List Context := go [] tokens
where
  go (history : List UInt32) : List UInt32 → List Context
    | [] => []
    | token :: rest => ⟨history,token⟩ :: go ((token::history).take window) rest

structure Plan (Context : Type*) (n : Nat) where
  inputs : List Context
  length_eq : inputs.length = n+1
  distinct : inputs.Nodup
  count_limit : n+1 ≤ 4096

/-- Input length is checked before deduplication and before querying the key. -/
def prepare {Context : Type*} [DecidableEq Context] (inputs : List Context) :
    Option (Sigma (Plan Context)) :=
  if hlimit : inputs.length ≤ 4096 then
    let distinct := inputs.dedup
    if hp : 0 < distinct.length then
      some ⟨distinct.length-1,⟨distinct,
        (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hp))).symm,
        List.nodup_dedup inputs,by
          have hd := (List.dedup_sublist inputs).length_le
          change inputs.dedup.length-1+1 ≤ 4096
          rw [Nat.sub_add_cancel (by change 1 ≤ distinct.length; omega)]
          exact hd.trans hlimit⟩⟩
    else none
  else none

def Plan.at {Context : Type*} {n : Nat} (plan : Plan Context n) (i : Fin (n+1)) : Context :=
  plan.inputs.get (i.cast plan.length_eq.symm)

theorem Plan.at_injective {Context : Type*} {n : Nat} (plan : Plan Context n) :
    Function.Injective plan.at := by
  intro i j h
  have he := plan.distinct.injective_get h
  have hv := congrArg (fun k : Fin plan.inputs.length => k.val) he
  exact Fin.ext hv

def Plan.words {Context : Type*} {n : Nat} (plan : Plan Context n)
    (key : Context → WatermarkScore.Word) : Fin (n+1) → WatermarkScore.Word :=
  fun i => key (plan.at i)

theorem Plan.pvaluePlan {Context : Type*} {n : Nat} (plan : Plan Context n) : WatermarkPValue.Plan n :=
  ⟨plan.count_limit⟩

def Plan.native {Context : Type*} {n : Nat} (plan : Plan Context n)
    (key : Context → WatermarkScore.Word) : Float :=
  WatermarkPValue.native plan.pvaluePlan (plan.words key)

theorem Plan.native_finite {Context : Type*} {n : Nat} (plan : Plan Context n)
    (key : Context → WatermarkScore.Word) : (plan.native key).isFinite = true :=
  WatermarkPValue.native_finite _ _

noncomputable def keySource (Context : Type*) : Measure (Context → WatermarkScore.Word) :=
  Measure.infinitePi (fun _ : Context => WatermarkPValue.wordMeasure)

instance keyProbability (Context : Type*) : IsProbabilityMeasure (keySource Context) := by
  unfold keySource
  infer_instance

@[fun_prop] theorem Plan.measurable_words {Context : Type*} {n : Nat} (plan : Plan Context n) :
    Measurable plan.words := by
  unfold Plan.words
  fun_prop

@[fun_prop] theorem Plan.measurable_native {Context : Type*} {n : Nat} (plan : Plan Context n) :
    Measurable plan.native :=
  (Measurable.of_discrete (f := WatermarkPValue.native plan.pvaluePlan)).comp plan.measurable_words

/-- Distinct context queries have the full product law, derived from the
random-function key ensemble and the actual checked input list. -/
theorem Plan.words_law {Context : Type*} {n : Nat} (plan : Plan Context n) :
    (keySource Context).map plan.words =
      Measure.infinitePi (fun _ : Fin (n+1) => WatermarkPValue.wordMeasure) := by
  exact Measure.map_infinitePi_infinitePi_of_inj plan.at_injective

theorem prefix_law (n : Nat) :
    WatermarkPValue.wordSource.map (fun (words : Nat → WatermarkScore.Word) (i : Fin (n+1)) => words i.val) =
      Measure.infinitePi (fun _ : Fin (n+1) => WatermarkPValue.wordMeasure) := by
  exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective

theorem Plan.native_law {Context : Type*} {n : Nat} (plan : Plan Context n) :
    (keySource Context).map plan.native = WatermarkPValue.wordSource.map
      (fun words => WatermarkPValue.native plan.pvaluePlan (fun i : Fin (n+1) => words i.val)) := by
  have h := congrArg (fun measure => measure.map (WatermarkPValue.native plan.pvaluePlan))
    (plan.words_law.trans (prefix_law n).symm)
  rw [Measure.map_map (Measurable.of_discrete) plan.measurable_words,
    Measure.map_map (Measurable.of_discrete) (by fun_prop)] at h
  simpa only [Plan.native,Function.comp_def] using! h

/-- Every admitted fixed token-context sequence is calibrated over the declared
random-function key law. Repeated inputs are eliminated by the checked plan. -/
theorem Plan.calibrated {Context : Type*} {n : Nat} (plan : Plan Context n)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    keySource Context {key | Numeric.IEEE.real (plan.native key) ≤ alpha} ≤ ENNReal.ofReal alpha := by
  have hset : MeasurableSet {output : Float | Numeric.IEEE.real output ≤ alpha} :=
    measurableSet_le (Measurable.of_discrete) measurable_const
  calc
    _ = ((keySource Context).map plan.native) {output | Numeric.IEEE.real output ≤ alpha} :=
      (Measure.map_apply plan.measurable_native hset).symm
    _ = (WatermarkPValue.wordSource.map (fun words => WatermarkPValue.native plan.pvaluePlan
        (fun i : Fin (n+1) => words i.val))) {output | Numeric.IEEE.real output ≤ alpha} := by
      rw [plan.native_law]
    _ ≤ ENNReal.ofReal alpha := by
      rw [Measure.map_apply (by fun_prop) hset]
      exact WatermarkPValue.calibrated plan.pvaluePlan alpha h0 h1

end Stochastic.WatermarkDetector
