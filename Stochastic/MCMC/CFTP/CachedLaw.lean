-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Law
@[expose] public section

namespace Stochastic.CFTP

/-- Extensionality compares actual cached images, with no quotienting of
executable maps or unverified representation change. -/
theorem StateMap.ext_apply {N : Nat} (left right : StateMap N)
    (h : ∀ state, left.apply state = right.apply state) : left = right := by
  cases left with
  | mk left =>
    cases right with
    | mk right =>
      congr 1
      apply Vector.ext
      intro i hi
      exact h ⟨i,hi⟩

theorem StateMap.prepend_associative {N : Nat} (first second third : StateMap N) :
    (first.prepend second).prepend third = first.prepend (second.prepend third) := by
  apply StateMap.ext_apply
  intro state
  simp only [StateMap.apply_prepend]

theorem StateMap.prepend_identity {N : Nat} (map : StateMap N) : map.prepend (StateMap.identity N) = map := by
  apply StateMap.ext_apply
  intro state
  rw [StateMap.apply_prepend,StateMap.apply_identity]

theorem StateMap.identity_prepend {N : Nat} (map : StateMap N) : (StateMap.identity N).prepend map = map := by
  apply StateMap.ext_apply
  intro state
  rw [StateMap.apply_prepend,StateMap.apply_identity]

noncomputable def cachedLaw {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N))
    (n : Nat) (recent : StateMap N) : PMF (Option (Fin N)) :=
  Until.runBudget (step positive maps) n recent

theorem cachedLaw_zero {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N)) (recent : StateMap N) :
    cachedLaw positive maps 0 recent = PMF.pure none := rfl

theorem cachedLaw_step {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N))
    (n : Nat) (recent : StateMap N) :
    cachedLaw positive maps (n+1) recent = maps.bind (fun older =>
      match (recent.prepend older).collapse positive with
      | some output => PMF.pure (some output)
      | none => cachedLaw positive maps n (recent.prepend older)) := by
  unfold cachedLaw
  rw [Until.runBudget]
  unfold step
  rw [bind_assoc]
  apply congrArg (fun f => maps >>= f)
  funext older
  dsimp only
  cases (recent.prepend older).collapse positive <;>
    simp only [pure_bind]
  rfl

theorem coalesced_cached_law {N : Nat} (positive : 0 < N) (recent : StateMap N)
    (older : PMF (StateMap N)) (output : Fin N) (h : recent.collapse positive = some output) :
    older.map (fun map => (recent.prepend map).collapse positive) = PMF.pure (some output) := by
  have he : (fun map => (recent.prepend map).collapse positive) = Function.const (StateMap N) (some output) :=
    funext (fun map => StateMap.coalescence_preserved positive recent map output h)
  rw [he,PMF.map_const]

/-- The actual early-stopping PMF interpreter equals collapse of the complete
IID map prefix. The program may stop reading older maps once coalescence is
observed; the proof uses their invariance and the correct composition order. -/
theorem cachedLaw_complete_prefix {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N))
    (n : Nat) (recent : StateMap N) :
    cachedLaw positive maps (n+1) recent =
      (mapLaw maps (n+1)).map (fun older => (recent.prepend older).collapse positive) := by
  induction n generalizing recent with
  | zero =>
    rw [cachedLaw_step,mapLaw,PMF.map_bind]
    apply congrArg maps.bind
    funext older
    simp only [mapLaw,PMF.pure_map,PMF.pure_map,StateMap.prepend_identity]
    cases h : (recent.prepend older).collapse positive <;> rfl
  | succ n ih =>
    rw [cachedLaw_step,mapLaw,PMF.map_bind]
    apply congrArg maps.bind
    funext older
    rw [PMF.map_comp]
    have he : (fun rest => (recent.prepend (older.prepend rest)).collapse positive) =
        (fun rest => ((recent.prepend older).prepend rest).collapse positive) := by
      funext rest
      rw [StateMap.prepend_associative]
    change (match (recent.prepend older).collapse positive with
      | some output => PMF.pure (some output)
      | none => cachedLaw positive maps (n+1) (recent.prepend older)) =
      (mapLaw maps (n+1)).map (fun rest => (recent.prepend (older.prepend rest)).collapse positive)
    rw [he]
    cases hc : (recent.prepend older).collapse positive with
    | none => exact ih (recent.prepend older)
    | some output => exact (coalesced_cached_law positive (recent.prepend older) _ output hc).symm

/-- Stationary and failure theorems now refer to the implemented stopping loop,
rather than an unrelated full-prefix evaluator. -/
theorem runBudget_law {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N)) (n : Nat) :
    runBudget (m := PMF) positive maps n = outputLaw positive maps n := by
  change cachedLaw positive maps n (StateMap.identity N) = _
  cases n with
  | zero => rfl
  | succ n =>
    rw [cachedLaw_complete_prefix,outputLaw,ite_eq_right (Nat.succ_ne_zero n)]
    apply congrArg (mapLaw maps (n+1)).map
    funext older
    rw [StateMap.identity_prepend]

end Stochastic.CFTP
