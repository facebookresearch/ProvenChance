-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Argmax.Basic
public import Init.Data.Fin.Fold
@[expose] public section
namespace Stochastic.OrderedArgmax
variable {α : Type*} [LinearOrder α]

def Precedes {m : Nat} (scores : Fin m → α) (a b : Fin m) : Prop :=
  scores a≤scores b ∧ (scores a=scores b → b≤a)

theorem precedes_refl {m : Nat} (scores : Fin m → α) (a : Fin m) : Precedes scores a a :=
  ⟨le_rfl,fun _ => le_rfl⟩

theorem precedes_trans {m : Nat} {scores : Fin m → α} {a b c : Fin m}
    (ab : Precedes scores a b) (bc : Precedes scores b c) : Precedes scores a c := by
  refine ⟨ab.1.trans bc.1,?_⟩
  intro equal
  have first : scores a=scores b := le_antisymm ab.1 (equal ▸ bc.1)
  have second : scores b=scores c := first.symm.trans equal
  exact (bc.2 second).trans (ab.2 first)

def step {m : Nat} (scores : Fin m → α) (best candidate : Fin m) : Fin m :=
  if scores best<scores candidate then candidate
  else if scores best=scores candidate ∧ candidate<best then candidate else best

theorem step_dominates {m : Nat} (scores : Fin m → α) (best candidate : Fin m) :
    Precedes scores best (step scores best candidate) ∧
      Precedes scores candidate (step scores best candidate) := by
  by_cases greater : scores best<scores candidate
  · rw [step,ite_eq_left greater]
    exact ⟨⟨greater.le,fun same => False.elim (greater.ne same)⟩,precedes_refl scores candidate⟩
  · rw [step,ite_eq_right greater]
    by_cases equal : scores best=scores candidate
    · by_cases earlier : candidate<best
      · rw [ite_eq_left ⟨equal,earlier⟩]
        exact ⟨⟨equal.le,fun _ => earlier.le⟩,precedes_refl scores candidate⟩
      · rw [ite_eq_right (by simp only [equal,true_and]; exact earlier)]
        exact ⟨precedes_refl scores best,⟨equal.ge,fun _ => le_of_not_gt earlier⟩⟩
    · rw [ite_eq_right (fun both => equal both.1)]
      exact ⟨precedes_refl scores best,⟨le_of_not_gt greater,
        fun same => False.elim (equal same.symm)⟩⟩

theorem fold_dominates {m : Nat} (scores : Fin m → α) (count : Nat)
    (candidates : Fin count → Fin m) (best : Fin m) :
    Precedes scores best (Fin.foldl count (fun state i => step scores state (candidates i)) best) ∧
      ∀ i,Precedes scores (candidates i) (Fin.foldl count (fun state j => step scores state (candidates j)) best) := by
  induction count generalizing best with
  | zero => exact ⟨precedes_refl scores best,fun i => Fin.elim0 i⟩
  | succ count ih =>
      rw [Fin.foldl_succ]
      have next := step_dominates scores best (candidates 0)
      have rest := ih (fun i => candidates i.succ) (step scores best (candidates 0))
      refine ⟨precedes_trans next.1 rest.1,?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact precedes_trans next.2 rest.1
      · exact rest.2 j

/-- Lean core's fold has a proved tail-recursive compiler implementation;
this scan uses constant stack space even at the vocabulary limit. -/
def chooseIterative {n : Nat} (scores : Fin (n+1) → α) : Fin (n+1) :=
  Fin.foldl (n+1) (step scores) 0

theorem choose_iterative_eq {n : Nat} (scores : Fin (n+1) → α) :
    chooseIterative scores=choose scores := by
  apply ((choose_eq_iff scores (chooseIterative scores)).mpr ?_).symm
  exact (fold_dominates scores (n+1) id 0).2

end Stochastic.OrderedArgmax
