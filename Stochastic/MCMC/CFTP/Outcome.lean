-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Prefix
@[expose] public section

namespace Stochastic.CFTP
open MeasureTheory

/-- The unbounded outcome selects the first certified finite acceptance.
The explicit none outcome represents divergence, with no substituted state. -/
noncomputable def outcome {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) : Option (Fin N) := by
  classical
  exact if h : ∃ n, prefixOutput positive images n source ≠ none then
    prefixOutput positive images (Nat.find h) source else none

theorem outcome_of_accepted {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) (n : Nat) (output : Fin N)
    (accepted : prefixOutput positive images n source = some output) :
    outcome positive images source = some output := by
  classical
  have h : ∃ budget, prefixOutput positive images budget source ≠ none :=
    ⟨n,by rw [accepted];exact Option.some_ne_none output⟩
  rw [outcome,dite_eq_left h]
  cases hc : prefixOutput positive images (Nat.find h) source with
  | none => exact False.elim (Nat.find_spec h hc)
  | some selected =>
    have he := prefixOutput_some_refines_le positive images source selected
      (Nat.find_min' h (by rw [accepted];exact Option.some_ne_none output)) hc
    exact congrArg some (Option.some.inj (he.symm.trans accepted))

theorem outcome_some_iff {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) (output : Fin N) :
    outcome positive images source = some output ↔ ∃ n, prefixOutput positive images n source = some output := by
  classical
  constructor
  · intro h
    unfold outcome at h
    split_ifs at h with accepted
    exact ⟨Nat.find accepted,h⟩
  · rintro ⟨n,h⟩
    exact outcome_of_accepted positive images source n output h

theorem outcome_none_iff {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) :
    outcome positive images source = none ↔ ∀ n, prefixOutput positive images n source = none := by
  constructor
  · intro h n
    cases hc : prefixOutput positive images n source with
    | none => rfl
    | some output =>
      have he := outcome_of_accepted positive images source n output hc
      rw [h] at he
      cases he
  · intro h
    unfold outcome
    split_ifs with accepted
    · exact h (Nat.find accepted)
    · rfl

theorem measurableSet_prefix {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (n : Nat) (value : Option (Fin N)) :
    MeasurableSet {source | prefixOutput positive images n source = value} :=
  (measurableSet_singleton value).preimage (measurable_prefixOutput positive images n)

theorem outcome_some_set {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (output : Fin N) :
    {source | outcome positive images source = some output} =
      ⋃ n, {source | prefixOutput positive images n source = some output} := by
  ext source
  simp only [Set.mem_ofPred_eq,Set.mem_iUnion,outcome_some_iff]

theorem outcome_none_set {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) :
    {source | outcome positive images source = none} =
      ⋂ n, {source | prefixOutput positive images n source = none} := by
  ext source
  simp only [Set.mem_ofPred_eq,Set.mem_iInter,outcome_none_iff]

theorem measurable_outcome {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) : Measurable (outcome positive images) := by
  have hm : ∀ value : Option (Fin N), MeasurableSet {source | outcome positive images source = value} := by
    intro value
    cases value with
    | none =>
      rw [outcome_none_set]
      exact MeasurableSet.iInter (fun n => measurableSet_prefix positive images n none)
    | some output =>
      rw [outcome_some_set]
      exact MeasurableSet.iUnion (fun n => measurableSet_prefix positive images n (some output))
  intro s _
  have he : outcome positive images ⁻¹' s = ⋃ value ∈ s, {source | outcome positive images source = value} := by
    ext source
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨outcome positive images source,h,rfl⟩
    · rintro ⟨value,h,hv⟩
      exact hv.symm ▸ h
  rw [he]
  exact MeasurableSet.iUnion (fun value => MeasurableSet.iUnion (fun _ => hm value))

end Stochastic.CFTP
