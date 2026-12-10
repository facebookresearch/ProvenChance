-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.BitChoices
public import Stochastic.MCMC.CFTP.UnboundedBridge
public import Stochastic.MCMC.CFTP.Plan
@[expose] public section
namespace Stochastic.CFTP

/-- The actual unbounded DDG map draw uses the cached exact choice weights. -/
def bitDraw {N L : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (data : CategoricalDigits.Weights L) (images : Fin L → StateMap N) (coin : m Bool) : m (StateMap N) := do
  let result ← data.runUnbounded coin
  return images result.1

def runUnboundedBits {N L : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (positive : 0 < N) (data : CategoricalDigits.Weights L) (images : Fin L → StateMap N) (coin : m Bool) : m (Fin N) :=
  haveI : Nonempty (Fin N) := ⟨⟨0,positive⟩⟩
  Until.run (step positive (bitDraw data images coin)) (StateMap.identity N)

/-- Preparation is completed outside the unbounded loop and before its first
entropy read. The same draw is instantiated in the deterministic interpreter. -/
def Plan.fromSourceUnbounded {N L : Nat} (plan : Plan N L) (reader : USize → IO ByteArray)
    (buffer : BitProgram.Buffer := {}) : IO (Fin N × BitProgram.Buffer) :=
  let data := BitChoices.prepared plan.kernel.choices
  runUnboundedBits plan.positive data plan.kernel.image (BitProgram.systemBit reader) buffer

/-- An accepted semantic DDG draw has the same native output and source
position when run at the cumulative position of its retained suffix. -/
theorem runUnbounded_draw_at {L : Nat} (data : CategoricalDigits.Weights L) (bits : Nat → Bool)
    (n : Nat) (choice : Fin L) (cost position : Nat)
    (accepted : data.streamExecution (data.remainingStream^[n] bits)=some ((choice,cost),position)) :
    data.runUnbounded (BitProgram.streamBit bits) (data.streamPosition bits n)=
      some ((choice,cost),data.streamPosition bits (n+1)) := by
  have h := data.draw_stream_of_semantic_result bits n choice cost position accepted
  change ((data.runUnbounded (BitProgram.streamBit bits)) (data.streamPosition bits n)).bind
    (fun result => some ((some result.1.1,result.1.2),result.2))=some ((some choice,cost),data.streamPosition bits (n+1)) at h
  cases hr : data.runUnbounded (BitProgram.streamBit bits) (data.streamPosition bits n) with
  | none => rw [hr,Option.bind_none] at h; cases h
  | some result =>
    rw [hr,Option.bind_some] at h
    have he := Option.some.inj h
    have hc : result.1.1=choice := Option.some.inj (congrArg (fun x => x.1.1) he)
    have hcost : result.1.2=cost := congrArg (fun x => x.1.2) he
    have hp : result.2=data.streamPosition bits (n+1) := congrArg Prod.snd he
    apply congrArg some
    exact Prod.ext (Prod.ext hc hcost) hp

theorem bitDraw_at {N L : Nat} (data : CategoricalDigits.Weights L) (images : Fin L → StateMap N)
    (bits : Nat → Bool) (n : Nat) (choice : Fin L) (cost position : Nat)
    (accepted : data.streamExecution (data.remainingStream^[n] bits)=some ((choice,cost),position)) :
    bitDraw data images (BitProgram.streamBit bits) (data.streamPosition bits n)=
      some (images choice,data.streamPosition bits (n+1)) := by
  unfold bitDraw
  rw [stateT_bind_apply,runUnbounded_draw_at data bits n choice cost position accepted,Option.bind_some]
  exact stateT_pure_apply _ _

/-- This source is defined only from proofs that every draw returned a category;
it never substitutes a category for divergence. -/
noncomputable def verifiedChoices {L : Nat} (mass : Speculative.Mass L) (bits : Nat → Bool)
    (accepted : ∀ n, BitChoices.observations mass bits n ≠ none) : Nat → Fin L :=
  fun n => (BitChoices.observations mass bits n).get (Option.isSome_iff_ne_none.mpr (accepted n))

theorem verifiedChoices_present {L : Nat} (mass : Speculative.Mass L) (bits : Nat → Bool)
    (accepted : ∀ n, BitChoices.observations mass bits n ≠ none) (n : Nat) :
    some (verifiedChoices mass bits accepted n)=BitChoices.observations mass bits n := by
  exact Option.some_get _

theorem verified_draw_at {N L : Nat} (mass : Speculative.Mass L) (images : Fin L → StateMap N)
    (bits : Nat → Bool) (accepted : ∀ n, BitChoices.observations mass bits n ≠ none) (n : Nat) :
    bitDraw (BitChoices.prepared mass) images (BitProgram.streamBit bits)
      ((BitChoices.prepared mass).streamPosition bits n)=
      some (images (verifiedChoices mass bits accepted n),(BitChoices.prepared mass).streamPosition bits (n+1)) := by
  let data := BitChoices.prepared mass
  cases hs : data.streamExecution (data.remainingStream^[n] bits) with
  | none =>
    have he : BitChoices.observations mass bits n=none := by
      change data.outcome (data.remainingStream^[n] bits)=none
      rw [← data.streamExecution_outcome,hs,Option.map_none]
    exact False.elim (accepted n he)
  | some result =>
    rcases result with ⟨⟨choice,cost⟩,position⟩
    have hc : verifiedChoices mass bits accepted n=choice := by
      apply Option.some.inj
      rw [verifiedChoices_present]
      change data.outcome (data.remainingStream^[n] bits)=some choice
      rw [← data.streamExecution_outcome,hs]
      rfl
    rw [hc]
    exact bitDraw_at data images bits n choice cost position hs

end Stochastic.CFTP
