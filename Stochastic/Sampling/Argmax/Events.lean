-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Argmax.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
@[expose] public section
namespace Stochastic.OrderedArgmax
open Set MeasureTheory

@[fun_prop] theorem measurable_choose (n : Nat) : Measurable (choose (α := ℝ) (n := n)) := by
  classical
  apply measurable_to_countable'
  intro index
  have event : (choose (α := ℝ) (n := n)) ⁻¹' {index}=
      {scores | ∀ j : Fin (n+1), scores j≤scores index ∧ (scores j=scores index → index≤j)} := by
    ext scores
    exact choose_eq_iff scores index
  rw [event]
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have ordered : MeasurableSet {scores : Fin (n+1) → ℝ | scores j≤scores index} :=
    measurableSet_le (measurable_pi_apply j) (measurable_pi_apply index)
  by_cases tie_order : index≤j
  · simpa only [tie_order,implies_true,and_true] using ordered
  · have different : MeasurableSet {scores : Fin (n+1) → ℝ | scores j≠scores index} :=
      (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply index)).compl
    simpa only [tie_order,imp_false,ofPred_and] using ordered.inter different

theorem update_winner_increase {α : Type*} [LinearOrder α] {n : Nat}
    (scores : Fin (n+1) → α) (index : Fin (n+1)) (old new : α) (increased : old≤new)
    (winner : choose (Function.update scores index old)=index) :
    choose (Function.update scores index new)=index := by
  classical
  apply (choose_eq_iff _ index).mpr
  have previous := (choose_eq_iff _ index).mp winner
  intro j
  by_cases same : j=index
  · subst j
    exact ⟨le_rfl,fun _ => le_rfl⟩
  · have lower := (previous j).1
    simp only [Function.update_self,Function.update_of_ne same] at lower ⊢
    refine ⟨lower.trans increased,?_⟩
    intro tied
    have old_tie : scores j=old := le_antisymm lower (increased.trans_eq tied.symm)
    have h := (previous j).2
    simp only [Function.update_self,Function.update_of_ne same] at h
    exact h old_tie

theorem update_noncoordinate_winners {α : Type*} [LinearOrder α] {n : Nat}
    (scores : Fin (n+1) → α) (index : Fin (n+1)) (old new : α)
    (old_other : choose (Function.update scores index old)≠index)
    (new_other : choose (Function.update scores index new)≠index) :
    choose (Function.update scores index old)=choose (Function.update scores index new) := by
  classical
  let left := choose (Function.update scores index old)
  let right := choose (Function.update scores index new)
  have left_other : left≠index := old_other
  have right_other : right≠index := new_other
  have l := choose_wins n (Function.update scores index old) right
  have r := choose_wins n (Function.update scores index new) left
  change (Function.update scores index old) right≤(Function.update scores index old) left ∧
    ((Function.update scores index old) right=(Function.update scores index old) left → left≤right) at l
  change (Function.update scores index new) left≤(Function.update scores index new) right ∧
    ((Function.update scores index new) left=(Function.update scores index new) right → right≤left) at r
  simp only [Function.update_of_ne left_other,Function.update_of_ne right_other] at l r
  have tied : scores right=scores left := le_antisymm l.1 r.1
  exact le_antisymm (l.2 tied) (r.2 tied.symm)

/-- Membership of an argmax in any set of labels is monotone in each
coordinate: upward for included labels and downward for excluded labels. -/
theorem update_event_monotone {n : Nat} (scores : Fin (n+1) → ℝ) (index : Fin (n+1))
    (labels : Set (Fin (n+1))) :
    IsLowerSet {value | choose (Function.update scores index value)∈labels} ∨
      IsUpperSet {value | choose (Function.update scores index value)∈labels} := by
  classical
  by_cases included : index∈labels
  · right
    intro x y increased member
    by_cases previous : choose (Function.update scores index x)=index
    · change choose (Function.update scores index y)∈labels
      exact Eq.mp (congrArg (fun k => k∈labels)
        (update_winner_increase scores index x y increased previous).symm) included
    · by_cases next : choose (Function.update scores index y)=index
      · change choose (Function.update scores index y)∈labels
        exact Eq.mp (congrArg (fun k => k∈labels) next.symm) included
      · change choose (Function.update scores index x)∈labels at member
        change choose (Function.update scores index y)∈labels
        exact Eq.mp (congrArg (fun k => k∈labels)
          (update_noncoordinate_winners scores index x y previous next)) member
  · left
    intro y x decreased member
    change choose (Function.update scores index y)∈labels at member
    have previous : choose (Function.update scores index y)≠index :=
      fun same => included (Eq.mp (congrArg (fun k => k∈labels) same) member)
    have next : choose (Function.update scores index x)≠index := by
      intro same
      exact previous (update_winner_increase scores index x y decreased same)
    change choose (Function.update scores index x)∈labels
    exact Eq.mp (congrArg (fun k => k∈labels)
      (update_noncoordinate_winners scores index y x previous next)) member

end Stochastic.OrderedArgmax
