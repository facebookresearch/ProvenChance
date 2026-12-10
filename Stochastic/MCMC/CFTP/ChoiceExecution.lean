-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.ChoiceStream
public import Stochastic.Sampling.StateTEquation
@[expose] public section

namespace Stochastic.CFTP

/-- Shared map draws read one fresh categorical coordinate and retain the
position of the unused suffix. This is the stateful map-source interpreter. -/
def mapDraw {N L : Nat} (images : Fin L → StateMap N) (source : Nat → Fin L) :
    StateT Nat Option (StateMap N) := fun position => some (images (source position),position+1)

def runMaps {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) : Nat → StateMap N → Nat → Option (Fin N) × Nat
  | 0,_,position => (none,position)
  | n+1,recent,position =>
    let next := recent.prepend (images (source position))
    match next.collapse positive with
    | some output => (some output,position+1)
    | none => runMaps positive images source n next (position+1)

theorem mapDraw_step {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (source : Nat → Fin L)
    (recent : StateMap N) (position : Nat) :
    step (m := StateT Nat Option) positive (mapDraw images source) recent position =
      some ((match (recent.prepend (images (source position))).collapse positive with
        | some output => Sum.inl output
        | none => Sum.inr (recent.prepend (images (source position)))),position+1) := by
  unfold step
  rw [stateT_bind_apply]
  unfold mapDraw
  rw [Option.bind_some]
  dsimp only
  cases (recent.prepend (images (source position))).collapse positive with
  | none => exact stateT_pure_apply _ _
  | some output => exact stateT_pure_apply _ _

/-- The semantic reference is the exact implemented stateful stopping loop,
including the source position retained after its first success. -/
theorem runMaps_interpretation {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (source : Nat → Fin L) (n : Nat)
    (recent : StateMap N) (position : Nat) :
    Until.runBudget (m := StateT Nat Option) (step positive (mapDraw images source)) n recent position =
      some (runMaps positive images source n recent position) := by
  induction n generalizing recent position with
  | zero => rfl
  | succ n ih =>
    rw [Until.runBudget,stateT_bind_apply,mapDraw_step,Option.bind_some]
    cases hc : (recent.prepend (images (source position))).collapse positive with
    | none => simpa only [runMaps,hc] using ih (recent.prepend (images (source position))) (position+1)
    | some output => simp only [runMaps,hc,stateT_pure_apply]

/-- Completing an already coalesced prefix cannot change its result. -/
theorem runMaps_complete_prefix {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (source : Nat → Fin L) (n : Nat)
    (recent : StateMap N) (position : Nat) :
    (runMaps positive images source (n+1) recent position).1 =
      (recent.prepend (composePrefix images (n+1) (fun i => source (position+i.val)))).collapse positive := by
  induction n generalizing recent position with
  | zero =>
    simp only [runMaps,composePrefix,Fin.val_zero,Nat.add_zero,StateMap.prepend_identity]
    cases (recent.prepend (images (source position))).collapse positive <;> rfl
  | succ n ih =>
    rw [runMaps,composePrefix]
    simp only [Fin.val_zero,Nat.add_zero]
    rw [← StateMap.prepend_associative]
    have he : Fin.tail (fun i : Fin (n+2) => source (position+i.val)) =
        (fun i : Fin (n+1) => source (position+1+i.val)) := by
      funext i
      simp only [Fin.tail,Fin.val_succ]
      congr 1
      omega
    rw [he]
    cases hc : (recent.prepend (images (source position))).collapse positive with
    | none => exact ih (recent.prepend (images (source position))) (position+1)
    | some output => exact (StateMap.coalescence_preserved positive _ _ output hc).symm

end Stochastic.CFTP
