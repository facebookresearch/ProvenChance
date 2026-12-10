-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.BitSimulation
public import Stochastic.MCMC.CFTP.StoppedBitCost
@[expose] public section
namespace Stochastic.CFTP
open MeasureTheory
open scoped ENNReal

/-- The actual unbounded bit loop stops at the exact regenerated bit position
of the first coalescing map prefix. -/
theorem unboundedBits_of_map_execution {N L : Nat} (positive : 0<N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (bits : Nat → Bool)
    (draws : ∀ n, BitChoices.observations mass bits n≠none) (value : Fin N) (position : Nat)
    (accepted : unboundedMaps positive images (verifiedChoices mass bits draws)=some (value,position)) :
    runUnboundedBits positive (BitChoices.prepared mass) images (BitProgram.streamBit bits) 0=
      some (value,(BitChoices.prepared mass).streamPosition bits position) := by
  have : Nonempty (Fin N) := ⟨⟨0,positive⟩⟩
  obtain ⟨fuel,hfuel⟩ := Until.run_stateT_some_has_budget
    (step positive (mapDraw images (verifiedChoices mass bits draws))) (StateMap.identity N) 0 (value,position) accepted
  rw [runMaps_interpretation] at hfuel
  have he := Option.some.inj hfuel
  have first := congrArg Prod.fst he
  have last := congrArg Prod.snd he
  have hb := bit_budget_interpretation positive mass images bits draws fuel (StateMap.identity N) 0
  simp only [CategoricalDigits.Weights.streamPosition] at hb
  rw [first,last] at hb
  exact Until.runBudget_stateT_some _ fuel (StateMap.identity N) 0 value _ hb

/-- On a terminating source, the history-dependent cost charge sums to the
actual consumed bit prefix, including zero-bit categorical draws. -/
theorem stoppedBitCost_of_map_execution {N L : Nat} (positive : 0<N) (mass : Speculative.Mass L)
    (images : Fin L → StateMap N) (bits : Nat → Bool)
    (draws : ∀ n, BitChoices.observations mass bits n≠none) (value : Fin N) (position : Nat)
    (accepted : unboundedMaps positive images (verifiedChoices mass bits draws)=some (value,position)) :
    stoppedBitCost positive mass images bits=((BitChoices.prepared mass).streamPosition bits position : ENNReal) := by
  let data := BitChoices.prepared mass
  let choices := verifiedChoices mass bits draws
  have source : BitChoices.observations mass bits=present choices :=
    funext (fun n => (verifiedChoices_present mass bits draws n).symm)
  have charges : ∀ n, stoppedBitCharge positive mass images n bits=
      if n<position then data.streamCost (data.remainingStream^[n] bits) else 0 := by
    intro n
    unfold stoppedBitCharge
    rw [resultSurvival_eq,source,optionalSurvival_present]
    simp only [mapCharge,Set.indicator_apply,Set.mem_ofPred_eq,
      unboundedMaps_prefix_none_iff positive images choices value position accepted n]
    by_cases before : n<position
    · simp only [before,ite_true,one_mul]
      rfl
    · simp only [before,ite_false,zero_mul]
  unfold stoppedBitCost
  simp_rw [charges]
  rw [tsum_eq_sum (s := Finset.range position) (fun n hn =>
    ite_eq_right (by simpa only [Finset.mem_range] using hn))]
  simp only [Finset.sum_ite_of_true (fun n hn => Finset.mem_range.mp hn)]
  have complete : ∀ j<position, data.streamExecution (data.remainingStream^[j] bits)≠none := by
    intro j _ failed
    have h := data.streamExecution_outcome (data.remainingStream^[j] bits)
    rw [failed,Option.map_none] at h
    exact draws j h.symm
  have cost := data.batchCost_eq_position_of_results bits position complete
  rw [CategoricalDigits.Weights.batchCost,Regeneration.totalCost] at cost
  exact (Finset.sum_range (fun n => data.streamCost (data.remainingStream^[n] bits))).trans cost

end Stochastic.CFTP
