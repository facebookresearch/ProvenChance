-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalBatchLaw
public import Stochastic.Verification.CategoricalBatch
@[expose] public section

/-! The same shared-stream native batch has the regenerative joint law and N-fold expected cost. -/

namespace Stochastic.CategoricalDigits
/-- Every accepted semantic draw is certified by an actual finite cached prefix. -/
theorem Weights.streamExecution_some_has_prefix {M : Nat} (data : Weights M)
    (bits : Nat → Bool) (i : Fin M) (cost position : Nat)
    (accepted : data.streamExecution bits=some ((i,cost),position)) :
    ∃ fuel, BitProgram.run (data.cachedSampler fuel) (fun j => bits j.val)=(some i,cost) ∧ position=cost := by
  by_cases h : ∀ j, data.weights j < data.denominator
  · rw [data.streamExecution_proper h] at accepted
    obtain ⟨fuel,hprefix,hposition⟩ := ((data.table h).streamExecution_some_iff bits i cost position).mp accepted
    refine ⟨fuel,?_,hposition⟩
    simp only [Weights.cachedSampler,dite_eq_left h,(data.table h).cachedSampler_correct]
    exact hprefix
  · rw [data.streamExecution_pure h] at accepted
    have he : ((data.pureIndex h,0),0)=((i,cost),position) := Option.some.inj accepted
    have hi : data.pureIndex h=i := congrArg (fun result => result.1.1) he
    have hc : cost=0 := (congrArg (fun result => result.1.2) he).symm
    have hp : position=0 := (congrArg (fun result => result.2) he).symm
    refine ⟨0,?_,hp.trans hc.symm⟩
    rw [Weights.cachedSampler,dite_eq_right h,← hi,hc]
    rfl

def Weights.streamPosition {M : Nat} (data : Weights M) (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => data.streamPosition bits n+
      executionCost (data.streamExecution (data.remainingStream^[n] bits))

/-- Iterating the retained stream follows the original source at the exact
cumulative number of consumed bits, even on the null divergence event. -/
theorem Weights.stream_iterate_suffix {M : Nat} (data : Weights M) (bits : Nat → Bool) (n : Nat) :
    data.remainingStream^[n] bits=FairBitStream.suffix (data.streamPosition bits n) bits := by
  induction n with
  | zero =>
      funext i
      simp only [Function.iterate_zero_apply,Weights.streamPosition,FairBitStream.suffix,Nat.zero_add]
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change FairBitStream.suffix
        (executionCost (data.streamExecution (data.remainingStream^[n] bits)))
        (data.remainingStream^[n] bits)=
        FairBitStream.suffix (data.streamPosition bits n+
          executionCost (data.streamExecution (data.remainingStream^[n] bits))) bits
      rw [ih]
      funext i
      exact congrArg bits (Nat.add_assoc _ _ _).symm

theorem Weights.draw_stream_of_semantic_result {M : Nat} (data : Weights M)
    (bits : Nat → Bool) (n : Nat) (i : Fin M) (cost localPosition : Nat)
    (accepted : data.streamExecution (data.remainingStream^[n] bits)=some ((i,cost),localPosition)) :
    data.draw none (BitProgram.streamBit bits) (data.streamPosition bits n)=
      some ((some i,cost),data.streamPosition bits (n+1)) := by
  obtain ⟨fuel,hprefix,_⟩ := data.streamExecution_some_has_prefix _ i cost localPosition accepted
  rw [data.stream_iterate_suffix bits n] at hprefix
  have h := data.draw_stream_unbounded_of_trace bits (data.streamPosition bits n) fuel i cost hprefix
  have hnext : data.streamPosition bits (n+1)=data.streamPosition bits n+cost := by
    simp only [Weights.streamPosition,accepted,executionCost]
  exact h.trans (congrArg (fun position => some ((some i,cost),position)) hnext.symm)

def Weights.streamOutputs {M : Nat} (data : Weights M) (bits : Nat → Bool) (n : Nat) : Option (Fin M) × Nat :=
  match data.streamExecution (data.remainingStream^[n] bits) with
  | none => (none,0)
  | some result => (some result.1.1,result.1.2)

/-- On every terminating batch, the native loop follows exactly the IID
regenerative outputs and advances the single shared source by their costs. -/
theorem Weights.sampleMany_stream_of_results {M : Nat} (data : Weights M)
    (bits : Nat → Bool) (n : Nat)
    (accepted : ∀ j < n, data.streamExecution (data.remainingStream^[j] bits) ≠ none) :
    data.sampleMany n none (BitProgram.streamBit bits) 0=
      some (Samples.fold (data.streamOutputs bits) n 0 {},data.streamPosition bits n) := by
  have trace : ∀ j < n, data.draw none (BitProgram.streamBit bits)
      (data.streamPosition bits j)=some (data.streamOutputs bits j,data.streamPosition bits (j+1)) := by
    intro j hj
    cases hs : data.streamExecution (data.remainingStream^[j] bits) with
    | none => exact False.elim (accepted j hj hs)
    | some result =>
        rcases result with ⟨⟨i,cost⟩,position⟩
        simpa only [Weights.streamOutputs,hs] using
          data.draw_stream_of_semantic_result bits j i cost position hs
  have h := data.sampleLoop_of_trace none (BitProgram.streamBit bits) (data.streamOutputs bits)
    (data.streamPosition bits) n 0 {} (by
      intro j hj
      simpa only [Nat.zero_add] using trace j hj)
  simpa only [Weights.sampleMany,Weights.streamPosition,Nat.zero_add] using h

open MeasureTheory
open scoped BigOperators ENNReal

theorem Weights.streamPosition_eq_sum {M : Nat} (data : Weights M) (bits : Nat → Bool) (n : Nat) :
    data.streamPosition bits n=∑ i : Fin n, executionCost (data.streamExecution (data.remainingStream^[i.val] bits)) := by
  induction n with
  | zero => simp only [Weights.streamPosition,Fin.sum_univ_zero]
  | succ n ih =>
      simp only [Weights.streamPosition,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,ih]

theorem Weights.batchCost_eq_position_of_results {M : Nat} (data : Weights M) (bits : Nat → Bool) (n : Nat)
    (accepted : ∀ j < n, data.streamExecution (data.remainingStream^[j] bits) ≠ none) :
    data.batchCost n bits=(data.streamPosition bits n : ENNReal) := by
  rw [Weights.batchCost,Regeneration.totalCost,data.streamPosition_eq_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases hs : data.streamExecution (data.remainingStream^[i.val] bits) with
  | none => exact False.elim (accepted i.val i.isLt hs)
  | some result =>
      simp only [Weights.streamCost,hs,executionCost]

theorem Samples.fold_query_balance {M : Nat} (outputs : Nat → Option (Fin M) × Nat)
    (positions : Nat → Nat) (count start : Nat) (samples : Samples M)
    (steps : ∀ j < count, positions (start+j+1)=positions (start+j)+(outputs (start+j)).2) :
    (Samples.fold outputs count start samples).queries+positions start=
      samples.queries+positions (start+count) := by
  induction count generalizing start samples with
  | zero => simp only [Samples.fold,Nat.add_zero]
  | succ count ih =>
      have first := steps 0 (by omega)
      simp only [Nat.add_zero] at first
      have rest : ∀ j < count, positions (start+1+j+1)=positions (start+1+j)+(outputs (start+1+j)).2 := by
        intro j hj
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using steps (j+1) (by omega)
      have h := ih (start+1) (samples.push (outputs start)) rest
      change (Samples.fold outputs count (start+1) (samples.push (outputs start))).queries+positions (start+1)=
        samples.queries+(outputs start).2+positions (start+1+count) at h
      change (Samples.fold outputs count (start+1) (samples.push (outputs start))).queries+positions start=
        samples.queries+positions (start+(count+1))
      have hp : start+1+count=start+(count+1) := by omega
      rw [hp] at h
      omega

theorem Weights.stream_fold_queries {M : Nat} (data : Weights M) (bits : Nat → Bool) (n : Nat) :
    (Samples.fold (data.streamOutputs bits) n 0 {}).queries=data.streamPosition bits n := by
  have h := Samples.fold_query_balance (data.streamOutputs bits) (data.streamPosition bits) n 0 {} (by
    intro j _
    simp only [Nat.zero_add,Weights.streamPosition,Weights.streamOutputs]
    cases data.streamExecution (data.remainingStream^[j] bits) <;> rfl)
  simpa only [Weights.streamPosition,Nat.zero_add,Nat.add_zero] using h

/-- Cost of the actual shared-stream batch. Divergence has infinite cost. -/
noncomputable def Weights.executedBatchCost {M : Nat} (data : Weights M) (n : Nat) (bits : Nat → Bool) : ENNReal :=
  match data.sampleMany n none (BitProgram.streamBit bits) 0 with
  | none => ∞
  | some result => result.1.queries

theorem Weights.executedBatchCost_eq_batchCost {M : Nat} (data : Weights M) (n : Nat) :
    data.executedBatchCost n=ᵐ[FairBitStream.measure] data.batchCost n := by
  have h : ∀ᵐ bits ∂FairBitStream.measure, ¬∃ i, data.batchResults n bits i=none := by
    rw [ae_iff]
    simpa only [not_not] using data.batch_no_divergence n
  filter_upwards [h] with bits hbits
  have accepted : ∀ j < n, data.streamExecution (data.remainingStream^[j] bits) ≠ none := by
    intro j hj hn
    exact hbits ⟨⟨j,hj⟩,hn⟩
  rw [Weights.executedBatchCost,data.sampleMany_stream_of_results bits n accepted]
  change ((Samples.fold (data.streamOutputs bits) n 0 {}).queries : ENNReal)=data.batchCost n bits
  rw [data.stream_fold_queries,data.batchCost_eq_position_of_results bits n accepted]

theorem Weights.executedBatchCost_expectation {M : Nat} (data : Weights M) (n : Nat) :
    (∫⁻ bits, data.executedBatchCost n bits ∂FairBitStream.measure)=
      (n : ENNReal)*(∫⁻ bits, data.streamCost bits ∂FairBitStream.measure) := by
  rw [lintegral_congr_ae (data.executedBatchCost_eq_batchCost n)]
  exact data.batchCost_expectation n

theorem Weights.executedBatchCost_entropy_window {M : Nat} (data : Weights M) (n : Nat) (hn : 0 < n) :
    (n : ℝ)*data.entropy ≤ (∫⁻ bits, data.executedBatchCost n bits ∂FairBitStream.measure).toReal ∧
      (∫⁻ bits, data.executedBatchCost n bits ∂FairBitStream.measure).toReal < (n : ℝ)*(data.entropy+2) := by
  rw [lintegral_congr_ae (data.executedBatchCost_eq_batchCost n)]
  exact data.batchCost_entropy_window n hn

end Stochastic.CategoricalDigits
