-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.UsedBudget
public import Stochastic.MCMC.CFTP.MapCost
@[expose] public section
namespace Stochastic.CFTP
open MeasureTheory
open scoped ENNReal

theorem unboundedMaps_prefix_at_position {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) (value : Fin N) (position : Nat)
    (accepted : unboundedMaps positive images source=some (value,position)) :
    prefixOutput positive images position source=some value := by
  have : Nonempty (Fin N) := ⟨⟨0,positive⟩⟩
  obtain ⟨n,hn⟩ := Until.run_stateT_some_has_budget (step positive (mapDraw images source))
    (StateMap.identity N) 0 (value,position) accepted
  rw [runMaps_interpretation] at hn
  have hp := Option.some.inj hn
  have first := congrArg Prod.fst hp
  have last := congrArg Prod.snd hp
  have used := runMaps_at_used_budget positive images source n (StateMap.identity N) 0 value first
  rw [last,Nat.sub_zero] at used
  have h := congrArg Prod.fst used
  rw [runMaps_prefix] at h
  exact h.trans first

theorem unboundedMaps_prefix_none_iff {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) (value : Fin N) (position : Nat)
    (accepted : unboundedMaps positive images source=some (value,position)) (n : Nat) :
    prefixOutput positive images n source=none ↔ n<position := by
  have : Nonempty (Fin N) := ⟨⟨0,positive⟩⟩
  constructor
  · intro failed
    by_contra hn
    have h := prefixOutput_some_refines_le positive images source value (Nat.le_of_not_gt hn)
      (unboundedMaps_prefix_at_position positive images source value position accepted)
    rw [failed] at h
    cases h
  · intro before
    cases hc : prefixOutput positive images n source with
    | none => rfl
    | some selected =>
      let result := runMaps positive images source n (StateMap.identity N) 0
      have first : result.1=some selected := (runMaps_prefix positive images source n).trans hc
      have he : Until.run (m := StateT Nat Option) (step positive (mapDraw images source)) (StateMap.identity N) 0=
          some (selected,result.2) :=
        Until.runBudget_stateT_some _ n (StateMap.identity N) 0 selected result.2
          ((runMaps_interpretation positive images source n (StateMap.identity N) 0).trans (congrArg some (Prod.ext first rfl)))
      change unboundedMaps positive images source=some (selected,result.2) at he
      rw [accepted] at he
      have last : position=result.2 := congrArg Prod.snd (Option.some.inj he)
      have cap := runMaps_position_cap positive images source n (StateMap.identity N) 0
      dsimp only [result] at last
      omega

/-- The expected-map charge is the exact source position of the executed
unbounded categorical-map loop on every terminating source. -/
theorem mapCost_of_execution {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) (value : Fin N) (position : Nat)
    (accepted : unboundedMaps positive images source=some (value,position)) :
    mapCost positive images source=(position : ENNReal) := by
  have charges : ∀ n, mapCharge positive images n source=if n<position then (1 : ENNReal) else 0 := by
    intro n
    simp only [mapCharge,Set.indicator_apply,Set.mem_ofPred_eq,
      unboundedMaps_prefix_none_iff positive images source value position accepted n]
  unfold mapCost
  simp_rw [charges]
  rw [tsum_eq_sum (s := Finset.range position) (fun n hn => by
    rw [ite_eq_right (by simpa only [Finset.mem_range] using hn)])]
  simp only [Finset.sum_ite_of_true (fun n hn => Finset.mem_range.mp hn),Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one]

end Stochastic.CFTP
