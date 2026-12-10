-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalComposition
public import Stochastic.Sampling.CategoricalFloat

@[expose] public section
namespace Stochastic.CategoricalDigits
open MeasureTheory ProbabilityTheory
open scoped ENNReal

def Weights.streamExecution {M : Nat} (data : Weights M) (bits : Nat → Bool) :
    Option ((Fin M × Nat) × Nat) := (data.runUnbounded (BitProgram.streamBit bits)) 0

theorem Weights.streamExecution_proper {M : Nat} (data : Weights M)
    (h : ∀ i, data.weights i < data.denominator) :
    data.streamExecution = (data.table h).streamExecution := by
  funext bits
  simp only [Weights.streamExecution,Weights.runUnbounded,dite_eq_left h]
  rfl

theorem Weights.streamExecution_pure {M : Nat} (data : Weights M)
    (h : ¬∀ i, data.weights i < data.denominator) :
    data.streamExecution = fun _ => some ((data.pureIndex h,0),0) := by
  funext bits
  simp only [Weights.streamExecution,Weights.runUnbounded,dite_eq_right h]
  rfl

theorem Weights.streamExecution_outcome {M : Nat} (data : Weights M) (bits : Nat → Bool) :
    (data.streamExecution bits).map (fun result => result.1.1) = data.outcome bits := by
  by_cases h : ∀ i, data.weights i < data.denominator
  · rw [data.streamExecution_proper h]
    simp only [Weights.outcome,dite_eq_left h]
    exact (data.table h).streamExecution_outcome bits
  · rw [data.streamExecution_pure h]
    simp only [Weights.outcome,dite_eq_right h]
    rfl

noncomputable def Weights.streamCost {M : Nat} (data : Weights M) (bits : Nat → Bool) : ENNReal :=
  match data.streamExecution bits with
  | none => ∞
  | some result => result.1.2

theorem Weights.streamCost_eq_queryCost {M : Nat} (data : Weights M) : data.streamCost=data.queryCost := by
  funext bits
  by_cases h : ∀ i, data.weights i < data.denominator
  · unfold Weights.streamCost
    rw [data.streamExecution_proper h]
    simp only [Weights.queryCost,dite_eq_left h]
    exact (data.table h).streamCost_eq_queryCost bits
  · unfold Weights.streamCost
    rw [data.streamExecution_pure h]
    simp only [Weights.queryCost,dite_eq_right h]
    exact Nat.cast_zero

theorem Weights.measurable_streamExecution {M : Nat} (data : Weights M) : Measurable data.streamExecution := by
  by_cases h : ∀ i, data.weights i < data.denominator
  · rw [data.streamExecution_proper h]
    exact (data.table h).measurable_streamExecution
  · rw [data.streamExecution_pure h]
    exact measurable_const

def Weights.remainingStream {M : Nat} (data : Weights M) (bits : Nat → Bool) : Nat → Bool :=
  FairBitStream.suffix (executionCost (data.streamExecution bits)) bits

theorem Weights.remaining_law_and_independence {M : Nat} (data : Weights M) :
    FairBitStream.measure.map data.remainingStream=FairBitStream.measure ∧
      IndepFun data.streamExecution data.remainingStream FairBitStream.measure := by
  by_cases h : ∀ i, data.weights i < data.denominator
  · have he : data.remainingStream=(data.table h).remainingStream := by
      funext bits
      unfold Weights.remainingStream Table.remainingStream
      rw [data.streamExecution_proper h]
    rw [data.streamExecution_proper h,he]
    exact (data.table h).remaining_law_and_independence
  · have he : data.remainingStream=id := by
      funext bits
      unfold Weights.remainingStream
      rw [data.streamExecution_pure h]
      simp only [executionCost,id]
      unfold FairBitStream.suffix
      funext i
      rw [Nat.zero_add]
    rw [data.streamExecution_pure h,he,Measure.map_id]
    exact ⟨rfl,indepFun_const_left _ _⟩

theorem Weights.stream_cost_entropy_window {M : Nat} (data : Weights M) :
    data.entropy ≤ (∫⁻ bits, data.streamCost bits ∂FairBitStream.measure).toReal ∧
      (∫⁻ bits, data.streamCost bits ∂FairBitStream.measure).toReal < data.entropy+2 := by
  rw [data.streamCost_eq_queryCost]
  exact data.actual_entropy_window

theorem FloatWeights.native_law {M : Nat} {raw : Vector Float M} (data : FloatWeights raw) (i : Fin M) :
    FairBitStream.measure {bits | (data.rational.normalized.streamExecution bits).map
      (fun result => result.1.1)=some i} =
      ENNReal.ofReal (Numeric.IEEE.real raw[i.val]/(∑ j : Fin M, Numeric.IEEE.real raw[j.val])) := by
  simp_rw [data.rational.normalized.streamExecution_outcome]
  exact data.exact_law i

end Stochastic.CategoricalDigits
