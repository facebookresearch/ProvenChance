-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Composition
public import Stochastic.Randomness.OptionalDomination
@[expose] public section

namespace Stochastic.CFTP
open scoped ENNReal

/-- Apply a random shared map to a separately sampled initial state. -/
noncomputable def randomApply {N : Nat} (maps : PMF (StateMap N)) (initial : PMF (Fin N)) : PMF (Fin N) :=
  maps.bind (fun map => initial.map map.apply)

/-- A stationary law is invariant under the actual one-step transition kernel.
This is a property of that kernel, rather than a premise about CFTP output. -/
def Stationary {N : Nat} (maps : PMF (StateMap N)) (initial : PMF (Fin N)) : Prop :=
  randomApply maps initial = initial

/-- The newest map is sampled first, followed by independently sampled older
maps. Every composition follows the implemented backward order. -/
noncomputable def mapLaw {N : Nat} (maps : PMF (StateMap N)) : Nat → PMF (StateMap N)
  | 0 => PMF.pure (StateMap.identity N)
  | n+1 => maps.bind (fun recent => (mapLaw maps n).map recent.prepend)

theorem stationary_composition {N : Nat} (maps : PMF (StateMap N)) (initial : PMF (Fin N))
    (h : Stationary maps initial) (n : Nat) : randomApply (mapLaw maps n) initial = initial := by
  induction n with
  | zero =>
    simp only [mapLaw,randomApply,PMF.pure_bind]
    have he : (StateMap.identity N).apply = id := funext StateMap.apply_identity
    rw [he,PMF.map_id]
  | succ n ih =>
    have hnext (recent : StateMap N) :
        ((mapLaw maps n).map recent.prepend).bind (fun map => initial.map map.apply) =
          (randomApply (mapLaw maps n) initial).map recent.apply := by
      rw [PMF.bind_map]
      unfold randomApply
      rw [PMF.map_bind]
      apply congrArg (mapLaw maps n).bind
      funext older
      rw [PMF.map_comp]
      apply congrArg initial.map
      funext state
      exact StateMap.apply_prepend recent older state
    unfold randomApply
    rw [mapLaw,PMF.bind_bind]
    simp_rw [hnext,ih]
    exact h

/-- The full optional law retains failure to coalesce; it never conditions on
success and never fills a failed run with an arbitrary initial state. -/
noncomputable def outputLaw {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N))
    (n : Nat) : PMF (Option (Fin N)) :=
  if n=0 then PMF.pure none else (mapLaw maps n).map (StateMap.collapse positive)

theorem coalesced_atom_le {N : Nat} (positive : 0 < N) (map : StateMap N)
    (initial : PMF (Fin N)) (output : Fin N) :
    (PMF.pure (map.collapse positive)) (some output) ≤ (initial.map map.apply) output := by
  classical
  by_cases he : map.collapse positive = some output
  · have hconst : map.apply = Function.const (Fin N) output :=
      funext ((StateMap.collapse_some positive map output).mp he)
    rw [he,hconst,PMF.map_const,PMF.pure_apply_self,PMF.pure_apply_self]
  · rw [PMF.pure_apply_of_ne _ _ (fun equality => he equality.symm)]
    exact zero_le

theorem successful_atom_le_stationary {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N))
    (initial : PMF (Fin N)) (h : Stationary maps initial) (n : Nat) (output : Fin N) :
    outputLaw positive maps n (some output) ≤ initial output := by
  cases n with
  | zero =>
    change (PMF.pure (none : Option (Fin N))) (some output) ≤ initial output
    rw [PMF.pure_apply_of_ne _ _ (by simp)]
    exact zero_le
  | succ n =>
    rw [outputLaw,ite_eq_right (Nat.succ_ne_zero n),← stationary_composition maps initial h (n+1)]
    unfold randomApply
    change ((mapLaw maps (n+1)).bind (fun map => PMF.pure (map.collapse positive))) (some output) ≤ _
    simp only [PMF.bind_apply]
    apply tsum_le_tsum
    intro map
    simpa only [mul_comm] using (mul_le_mul_left (coalesced_atom_le positive map initial output)
      ((mapLaw maps (n+1)) map))

/-- Every event is controlled by the actual probability of failure to coalesce.
This includes events containing the failure outcome itself. -/
theorem finite_budget_approximation {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N))
    (initial : PMF (Fin N)) (h : Stationary maps initial) (n : Nat) :
    LawApproximation (outputLaw positive maps n) (initial.map some) 1
      (outputLaw positive maps n none) := by
  apply LawApproximation.optional_domination
  · intro output
    have he : (initial.map some) (some output) = initial output := by
      simp [PMF.map_apply,Option.some.injEq,tsum_fintype]
    rw [he]
    exact successful_atom_le_stationary positive maps initial h n output
  · exact le_rfl

end Stochastic.CFTP
