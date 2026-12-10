-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.BitExecution
public import Stochastic.MCMC.CFTP.OptionalStream
@[expose] public section
namespace Stochastic.CFTP

/-- Each native DDG transition agrees with the regenerated category and its
exact cumulative bit position. -/
theorem bit_step_at {N L : Nat} (positive : 0 < N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (bits : Nat → Bool)
    (accepted : ∀ n, BitChoices.observations mass bits n ≠ none) (recent : StateMap N) (n : Nat) :
    step positive (bitDraw (BitChoices.prepared mass) images (BitProgram.streamBit bits)) recent
      ((BitChoices.prepared mass).streamPosition bits n)=
      some ((match (recent.prepend (images (verifiedChoices mass bits accepted n))).collapse positive with
        | some value => Sum.inl value
        | none => Sum.inr (recent.prepend (images (verifiedChoices mass bits accepted n)))),
        (BitChoices.prepared mass).streamPosition bits (n+1)) := by
  unfold step
  rw [stateT_bind_apply,verified_draw_at mass images bits accepted n,Option.bind_some]
  dsimp only
  cases (recent.prepend (images (verifiedChoices mass bits accepted n))).collapse positive with
  | none => exact stateT_pure_apply _ _
  | some value => exact stateT_pure_apply _ _

/-- Every finite native CFTP execution follows the same first coalescing
category prefix and stops at its actual consumed bit position. -/
theorem bit_budget_interpretation {N L : Nat} (positive : 0 < N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (bits : Nat → Bool)
    (accepted : ∀ n, BitChoices.observations mass bits n ≠ none) (fuel : Nat) (recent : StateMap N) (start : Nat) :
    Until.runBudget (m := StateT Nat Option)
      (step positive (bitDraw (BitChoices.prepared mass) images (BitProgram.streamBit bits))) fuel recent
      ((BitChoices.prepared mass).streamPosition bits start)=
      some ((runMaps positive images (verifiedChoices mass bits accepted) fuel recent start).1,
        (BitChoices.prepared mass).streamPosition bits
          (runMaps positive images (verifiedChoices mass bits accepted) fuel recent start).2) := by
  induction fuel generalizing recent start with
  | zero => rfl
  | succ fuel ih =>
    rw [Until.runBudget,stateT_bind_apply,bit_step_at,Option.bind_some]
    cases hc : (recent.prepend (images (verifiedChoices mass bits accepted start))).collapse positive with
    | none => simpa only [runMaps,hc] using ih (recent.prepend (images (verifiedChoices mass bits accepted start))) (start+1)
    | some value => simp only [runMaps,hc,stateT_pure_apply]

def unboundedBitOutput {N L : Nat} (positive : 0 < N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (bits : Nat → Bool) : Option (Fin N) :=
  (runUnboundedBits positive (BitChoices.prepared mass) images (BitProgram.streamBit bits) 0).map Prod.fst

theorem unboundedBitOutput_some_iff {N L : Nat} (positive : 0 < N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (bits : Nat → Bool)
    (accepted : ∀ n, BitChoices.observations mass bits n ≠ none) (value : Fin N) :
    unboundedBitOutput positive mass images bits=some value ↔
      outcome positive images (verifiedChoices mass bits accepted)=some value := by
  have : Nonempty (Fin N) := ⟨⟨0,positive⟩⟩
  let choices := verifiedChoices mass bits accepted
  constructor
  · intro output
    obtain ⟨result,hr,hvalue⟩ := Option.map_eq_some_iff.mp output
    obtain ⟨n,hn⟩ := Until.run_stateT_some_has_budget
      (step positive (bitDraw (BitChoices.prepared mass) images (BitProgram.streamBit bits)))
      (StateMap.identity N) 0 result hr
    have hi := bit_budget_interpretation positive mass images bits accepted n (StateMap.identity N) 0
    simp only [CategoricalDigits.Weights.streamPosition] at hi
    rw [hi] at hn
    have hv := congrArg (fun result => result.1) (Option.some.inj hn)
    rw [hvalue,runMaps_prefix] at hv
    exact outcome_of_accepted positive images choices n value hv
  · intro output
    obtain ⟨n,hn⟩ := (outcome_some_iff positive images choices value).mp output
    let result := runMaps positive images choices n (StateMap.identity N) 0
    have hv : result.1=some value := by rw [runMaps_prefix]; exact hn
    have hb := bit_budget_interpretation positive mass images bits accepted n (StateMap.identity N) 0
    simp only [CategoricalDigits.Weights.streamPosition] at hb
    rw [hv] at hb
    have hr : runUnboundedBits positive (BitChoices.prepared mass) images (BitProgram.streamBit bits) 0=
        some (value,(BitChoices.prepared mass).streamPosition bits result.2) :=
      Until.runBudget_stateT_some _ n (StateMap.identity N) 0 value _ hb
    exact congrArg (Option.map Prod.fst) hr

/-- The pointwise equality applies on the proved almost-sure set of terminating
DDG draws. No category is introduced on the remaining null set. -/
theorem unboundedBitOutput_eq_optional {N L : Nat} (positive : 0 < N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (bits : Nat → Bool)
    (accepted : ∀ n, BitChoices.observations mass bits n ≠ none) :
    unboundedBitOutput positive mass images bits=
      OptionalStream.output positive images (BitChoices.observations mass bits) := by
  have he : (fun n => some (verifiedChoices mass bits accepted n))=BitChoices.observations mass bits :=
    funext (verifiedChoices_present mass bits accepted)
  rw [← he,OptionalStream.output_of_some]
  cases hleft : unboundedBitOutput positive mass images bits with
  | none =>
    cases hright : outcome positive images (verifiedChoices mass bits accepted) with
    | none => rfl
    | some value =>
      have impossible := (unboundedBitOutput_some_iff positive mass images bits accepted value).mpr hright
      rw [hleft] at impossible
      cases impossible
  | some value => exact ((unboundedBitOutput_some_iff positive mass images bits accepted value).mp hleft).symm

end Stochastic.CFTP
