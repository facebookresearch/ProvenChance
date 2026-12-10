-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.UnboundedBridge
@[expose] public section
namespace Stochastic.CFTP

theorem runMaps_position_cap {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) (n : Nat) (recent : StateMap N) (start : Nat) :
    (runMaps positive images source n recent start).2 ≤ start+n := by
  induction n generalizing recent start with
  | zero => exact le_refl _
  | succ n ih =>
    rw [runMaps]
    cases (recent.prepend (images (source start))).collapse positive with
    | some value => dsimp only;omega
    | none =>
      dsimp only
      have h := ih (recent.prepend (images (source start))) (start+1)
      omega

theorem runMaps_some_advances {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) (n : Nat) (recent : StateMap N) (start : Nat) (value : Fin N)
    (accepted : (runMaps positive images source n recent start).1=some value) :
    start < (runMaps positive images source n recent start).2 := by
  induction n generalizing recent start with
  | zero => cases accepted
  | succ n ih =>
    rw [runMaps] at accepted ⊢
    cases hc : (recent.prepend (images (source start))).collapse positive with
    | some output => dsimp only;omega
    | none =>
      dsimp only
      have h := ih (recent.prepend (images (source start))) (start+1) (by simpa only [hc] using accepted)
      omega

/-- An accepted cached run needs exactly its consumed number of map draws.
Increasing the budget after its stopping position cannot change its result. -/
theorem runMaps_at_used_budget {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) (n : Nat) (recent : StateMap N) (start : Nat) (value : Fin N)
    (accepted : (runMaps positive images source n recent start).1=some value) :
    runMaps positive images source ((runMaps positive images source n recent start).2-start) recent start=
      runMaps positive images source n recent start := by
  induction n generalizing recent start with
  | zero => cases accepted
  | succ n ih =>
    rw [runMaps] at accepted ⊢
    cases hc : (recent.prepend (images (source start))).collapse positive with
    | some output =>
      dsimp only
      have he : start+1-start=1 := by omega
      rw [he,runMaps,hc]
    | none =>
      simp only [hc] at accepted
      dsimp only
      have smaller := ih (recent.prepend (images (source start))) (start+1) accepted
      have positiveUsed := runMaps_some_advances positive images source n
        (recent.prepend (images (source start))) (start+1) value accepted
      have he : (runMaps positive images source n (recent.prepend (images (source start))) (start+1)).2-start=
          ((runMaps positive images source n (recent.prepend (images (source start))) (start+1)).2-(start+1))+1 := by omega
      rw [he,runMaps,hc]
      exact smaller

end Stochastic.CFTP
