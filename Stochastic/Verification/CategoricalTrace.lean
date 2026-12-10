-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Verification.CategoricalContracts
public import Stochastic.Sampling.BitBufferRefinement

@[expose] public section
namespace Stochastic.CategoricalDigits

/-- Exact decoding makes preparation unique; proof fields carry no choices. -/
theorem FloatWeights.ext {M : Nat} {raw : Vector Float M}
    (left right : FloatWeights raw) : left=right := by
  have hv : left.rational.values=right.rational.values := by
    apply Vector.ext
    intro i hi
    exact Option.some.inj ((left.decoded ⟨i,hi⟩).symm.trans (right.decoded ⟨i,hi⟩))
  cases left with
  | mk leftR leftDecoded =>
    cases right with
    | mk rightR rightDecoded =>
      cases leftR
      cases rightR
      cases hv
      rfl

/-- The validated native parser returns this very preparation, rather than
merely some distribution with the same normalized probabilities. -/
theorem FloatWeights.prepare_eq_some {M : Nat} {raw : Vector Float M}
    (data : FloatWeights raw) : FloatWeights.prepare raw=some data := by
  obtain ⟨actual,hactual⟩ := FloatWeights.prepare_complete raw
    data.valid.1 data.valid.2.1 data.valid.2.2
  rw [hactual,data.ext actual]

/-- A finite accepted trace certifies the same unbounded native transitions
on the complete source, with its actual stopping cost and source position. -/
theorem Weights.streamExecution_of_prefix {M : Nat} (data : Weights M)
    (bits : Nat → Bool) (fuel : Nat) (i : Fin M) (cost : Nat)
    (htrace : BitProgram.run (data.cachedSampler fuel) (FairBitStream.take fuel bits)=(some i,cost)) :
    data.streamExecution bits=some ((i,cost),cost) := by
  by_cases h : ∀ j, data.weights j < data.denominator
  · rw [data.streamExecution_proper h]
    apply ((data.table h).streamExecution_some_iff bits i cost cost).mpr
    refine ⟨fuel,?_,rfl⟩
    rw [data.cachedSampler_correct] at htrace
    simp only [Weights.sampler,dite_eq_left h] at htrace
    change BitProgram.run ((data.table h).sampler fuel) (fun j => bits j.val)=(some i,cost) at htrace
    exact htrace
  · have he : (some (data.pureIndex h),0)=(some i,cost) := by
      simpa only [Weights.cachedSampler,dite_eq_right h,BitProgram.run] using htrace
    have hi := Option.some.inj (Prod.mk.inj he).1
    have hc := (Prod.mk.inj he).2
    rw [data.streamExecution_pure h,← hi,← hc]

/-- The shared buffered interpreter consumes exactly the traced queries and
retains the exact final word, offset and request counter. -/
theorem Weights.interpret_tape_of_trace {M : Nat} (data : Weights M)
    (fuel : Nat) (source : Nat → UInt64) (start : Nat) (result : Option (Fin M)) (cost : Nat)
    (htrace : BitProgram.run (data.cachedSampler fuel) (BitProgram.tapeBits source start fuel)=(result,cost)) :
    BitProgram.interpret (BitProgram.tapeBit source) (data.cachedSampler fuel)
      (BitProgram.tapeState source start).1 (BitProgram.tapeState source start).2 =
      (((result,cost),(BitProgram.tapeState source (start+cost)).1),
        (BitProgram.tapeState source (start+cost)).2) := by
  rw [BitProgram.interpret_tape,htrace]

end Stochastic.CategoricalDigits
