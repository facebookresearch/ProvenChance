-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalBatchExecution
public import Stochastic.Sampling.StateTEquation
@[expose] public section
namespace Stochastic.CategoricalDigits

/-- Every accepted semantic DDG draw at an arbitrary retained suffix is the
same actual unbounded draw at the cumulative original source position. -/
theorem Weights.runUnbounded_semantic_at {M : Nat} (data : Weights M) (bits : Nat → Bool)
    (start : Nat) (i : Fin M) (cost position : Nat)
    (accepted : data.streamExecution (FairBitStream.suffix start bits)=some ((i,cost),position)) :
    data.runUnbounded (BitProgram.streamBit bits) start=some ((i,cost),start+cost) := by
  obtain ⟨fuel,finiteTrace,_⟩ := data.streamExecution_some_has_prefix _ i cost position accepted
  have h := data.draw_stream_unbounded_of_trace bits start fuel i cost finiteTrace
  change (data.runUnbounded (BitProgram.streamBit bits) start).bind
    (fun result => some ((some result.1.1,result.1.2),result.2))=some ((some i,cost),start+cost) at h
  cases hr : data.runUnbounded (BitProgram.streamBit bits) start with
  | none => rw [hr,Option.bind_none] at h; cases h
  | some result =>
    rw [hr,Option.bind_some] at h
    have he := Option.some.inj h
    have category : result.1.1=i := Option.some.inj (congrArg (fun value => value.1.1) he)
    have queries : result.1.2=cost := congrArg (fun value => value.1.2) he
    have next : result.2=start+cost := congrArg Prod.snd he
    exact congrArg some (Prod.ext (Prod.ext category queries) next)

/-- Adaptive caching changes the selected DDG table, but the same stream is
retained at its exact original position. -/
theorem Weights.remaining_semantic_at {M : Nat} (data : Weights M) (bits : Nat → Bool)
    (start : Nat) (i : Fin M) (cost position : Nat)
    (accepted : data.streamExecution (FairBitStream.suffix start bits)=some ((i,cost),position)) :
    data.remainingStream (FairBitStream.suffix start bits)=FairBitStream.suffix (start+cost) bits := by
  unfold Weights.remainingStream
  rw [accepted]
  change FairBitStream.suffix cost (FairBitStream.suffix start bits)=FairBitStream.suffix (start+cost) bits
  funext n
  exact congrArg bits (Nat.add_assoc start cost n).symm

end Stochastic.CategoricalDigits
