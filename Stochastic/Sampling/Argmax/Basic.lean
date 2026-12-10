-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.RealOrderEvents
public import Mathlib.Data.Fin.Basic
@[expose] public section
namespace Stochastic.OrderedArgmax
open Set
variable {α : Type*} [LinearOrder α]

/-- A single executable comparison rule, selecting the smallest index on
ties. It specializes to rational decoded machine scores and ideal reals. -/
def choose : {n : Nat} → (Fin (n+1) → α) → Fin (n+1)
  | 0,_ => 0
  | n+1,scores =>
    let tail := choose (fun i : Fin (n+1) => scores i.succ)
    if scores 0<scores tail.succ then tail.succ else 0

def Wins {n : Nat} (scores : Fin (n+1) → α) (index : Fin (n+1)) : Prop :=
  ∀ j,scores j≤scores index ∧ (scores j=scores index → index≤j)

theorem choose_wins (n : Nat) : ∀ scores : Fin (n+1) → α, Wins scores (choose scores) := by
  induction n with
  | zero =>
      intro scores j
      have same : j=0 := Fin.eq_zero j
      subst j
      exact ⟨le_rfl,fun _ => le_rfl⟩
  | succ n ih =>
      intro scores
      let tail := choose (fun i : Fin (n+1) => scores i.succ)
      have best := ih (fun i : Fin (n+1) => scores i.succ)
      change Wins scores (if scores 0<scores tail.succ then tail.succ else 0)
      split_ifs with bigger
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · exact ⟨bigger.le,fun same => False.elim (bigger.ne same)⟩
        · exact ⟨(best k).1,fun same => Fin.succ_le_succ_iff.mpr ((best k).2 same)⟩
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · exact ⟨le_rfl,fun _ => le_rfl⟩
        · exact ⟨(best k).1.trans (le_of_not_gt bigger),fun _ => Fin.zero_le _⟩

theorem choose_eq_iff {n : Nat} (scores : Fin (n+1) → α) (index : Fin (n+1)) :
    choose scores=index ↔ Wins scores index := by
  constructor
  · intro same
    exact same ▸ choose_wins n scores
  · intro target
    have actual := choose_wins n scores
    have score_equal : scores index=scores (choose scores) :=
      le_antisymm (actual index).1 (target (choose scores)).1
    exact le_antisymm ((actual index).2 score_equal) ((target (choose scores)).2 score_equal.symm)

end Stochastic.OrderedArgmax
