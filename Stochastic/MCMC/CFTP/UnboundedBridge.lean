-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.ChoiceExecution
public import Stochastic.MCMC.CFTP.StationaryOutcome
@[expose] public section
namespace Stochastic.CFTP
open MeasureTheory

/-- The actual kernel-visible least fixed point retains the position of the
first coalescing prefix; the nonempty witness never supplies an output. -/
def unboundedMaps {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (source : Nat → Fin L) : Option (Fin N × Nat) :=
  haveI : Nonempty (Fin N) := ⟨⟨0,positive⟩⟩
  Until.run (m := StateT Nat Option) (step positive (mapDraw images source)) (StateMap.identity N) 0

theorem runMaps_prefix {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (source : Nat → Fin L) (n : Nat) :
    (runMaps positive images source n (StateMap.identity N) 0).1 = prefixOutput positive images n source := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [runMaps_complete_prefix,StateMap.identity_prepend]
    simp only [prefixOutput,finiteOutput,ite_eq_right (Nat.succ_ne_zero n),Nat.zero_add]
    congr 2

theorem outcome_iff_unboundedMaps {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (source : Nat → Fin L) (output : Fin N) :
    outcome positive images source = some output ↔ ∃ position, unboundedMaps positive images source = some (output,position) := by
  have : Nonempty (Fin N) := ⟨⟨0,positive⟩⟩
  rw [outcome_some_iff]
  constructor
  · rintro ⟨n,accepted⟩
    let result := runMaps positive images source n (StateMap.identity N) 0
    have he : result.1 = some output := by
      rw [runMaps_prefix]
      exact accepted
    refine ⟨result.2,?_⟩
    apply Until.runBudget_stateT_some (step positive (mapDraw images source)) n (StateMap.identity N) 0 output result.2
    rw [runMaps_interpretation]
    apply congrArg some
    exact Prod.ext he rfl
  · rintro ⟨position,accepted⟩
    change Until.run (m := StateT Nat Option) (step positive (mapDraw images source)) (StateMap.identity N) 0 = some (output,position) at accepted
    obtain ⟨n,hn⟩ := Until.run_stateT_some_has_budget (step positive (mapDraw images source)) (StateMap.identity N) 0 (output,position) accepted
    rw [runMaps_interpretation] at hn
    have he := congrArg Prod.fst (Option.some.inj hn)
    exact ⟨n,(runMaps_prefix positive images source n).symm.trans he⟩

/-- The measure theorem refers to the output of the actual unbounded stateful
loop, including failure, rather than an unrelated limiting distribution. -/
theorem unboundedMaps_output {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (source : Nat → Fin L) :
    (unboundedMaps positive images source).map Prod.fst = outcome positive images source := by
  cases hc : unboundedMaps positive images source with
  | none =>
    cases ho : outcome positive images source with
    | none => rfl
    | some output =>
      obtain ⟨position,hp⟩ := (outcome_iff_unboundedMaps positive images source output).mp ho
      rw [hc] at hp
      cases hp
  | some result =>
    exact ((outcome_iff_unboundedMaps positive images source result.1).mpr ⟨result.2,hc⟩).symm

theorem Kernel.unboundedMaps_stationary_law {N L : Nat} (kernel : Kernel N L)
    (initial : Speculative.Mass N) (positive : 0 < N)
    (stationary : StationaryCertificate kernel initial) (coalescence : kernel.failureMass positive < 1) :
    (ChoiceStream.measure kernel.choices.pmf).map
      (fun source => (unboundedMaps positive kernel.image source).map Prod.fst) = (initial.pmf.map some).toMeasure := by
  simp_rw [unboundedMaps_output]
  exact kernel.outcome_stationary_law initial positive stationary coalescence

end Stochastic.CFTP
