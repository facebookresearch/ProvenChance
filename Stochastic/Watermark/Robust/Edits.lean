-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Finset.Card
@[expose] public section

namespace Stochastic.WatermarkEdits

/-- A Levenshtein alignment with its exact unit edit cost. Keeping a token
costs zero; insertion, deletion and substitution cost one. The constructors
allow an edit anywhere, including at either end of the text. -/
inductive Alignment {Token : Type*} : List Token → List Token → Nat → Prop
  | nil : Alignment [] [] 0
  | keep (token : Token) {left right : List Token} {cost : Nat}
      (tail : Alignment left right cost) : Alignment (token :: left) (token :: right) cost
  | delete (token : Token) {left right : List Token} {cost : Nat}
      (tail : Alignment left right cost) : Alignment (token :: left) right (cost + 1)
  | insert (token : Token) {left right : List Token} {cost : Nat}
      (tail : Alignment left right cost) : Alignment left (token :: right) (cost + 1)
  | substitute (before after : Token) {left right : List Token} {cost : Nat}
      (tail : Alignment left right cost) : Alignment (before :: left) (after :: right) (cost + 1)

theorem Alignment.symm {Token : Type*} {left right : List Token} {cost : Nat}
    (alignment : Alignment left right cost) : Alignment right left cost := by
  induction alignment with
  | nil => exact .nil
  | keep token _ ih => exact .keep token ih
  | delete token _ ih => exact .insert token ih
  | insert token _ ih => exact .delete token ih
  | substitute before after _ ih => exact .substitute after before ih

theorem Alignment.map {Token Other : Type*} (f : Token → Other)
    {left right : List Token} {cost : Nat} (alignment : Alignment left right cost) :
    Alignment (left.map f) (right.map f) cost := by
  induction alignment with
  | nil => exact .nil
  | keep token _ ih => exact .keep (f token) ih
  | delete token _ ih => exact .delete (f token) ih
  | insert token _ ih => exact .insert (f token) ih
  | substitute before after _ ih => exact .substitute (f before) (f after) ih

theorem Alignment.refl {Token : Type*} (tokens : List Token) : Alignment tokens tokens 0 := by
  induction tokens with
  | nil => exact .nil
  | cons token tail ih => exact .keep token ih

theorem Alignment.length_le {Token : Type*} {left right : List Token} {cost : Nat}
    (alignment : Alignment left right cost) : right.length ≤ left.length + cost := by
  induction alignment with
  | nil => simp
  | keep _ _ ih => simp only [List.length_cons]; omega
  | delete _ _ ih => simp only [List.length_cons]; omega
  | insert _ _ ih => simp only [List.length_cons]; omega
  | substitute _ _ _ ih => simp only [List.length_cons]; omega

theorem insert_sdiff_subset {Token : Type*} [DecidableEq Token]
    (token : Token) (left right : Finset Token) :
    (insert token left) \ right ⊆ insert token (left \ right) := by
  intro value member
  obtain ⟨present, absent⟩ := Finset.mem_sdiff.mp member
  rcases Finset.mem_insert.mp present with same | previous
  · exact Finset.mem_insert.mpr (Or.inl same)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨previous, absent⟩))

theorem sdiff_insert_subset {Token : Type*} [DecidableEq Token]
    (token : Token) (left right : Finset Token) :
    left \ (insert token right) ⊆ left \ right := by
  intro value member
  obtain ⟨present, absent⟩ := Finset.mem_sdiff.mp member
  exact Finset.mem_sdiff.mpr ⟨present, fun previous => absent (Finset.mem_insert_of_mem previous)⟩

theorem insert_sdiff_insert_subset {Token : Type*} [DecidableEq Token]
    (token : Token) (left right : Finset Token) :
    (insert token left) \ (insert token right) ⊆ left \ right := by
  intro value member
  obtain ⟨present, absent⟩ := Finset.mem_sdiff.mp member
  rcases Finset.mem_insert.mp present with same | previous
  · exact False.elim (absent (Finset.mem_insert.mpr (Or.inl same)))
  · exact Finset.mem_sdiff.mpr
      ⟨previous, fun seen => absent (Finset.mem_insert_of_mem seen)⟩

/-- Deduplication cannot amplify token loss: at most cost distinct original
tokens disappear under any cost-edit alignment, even with repeated tokens. -/
theorem Alignment.lost_le {Token : Type*} [DecidableEq Token]
    {left right : List Token} {cost : Nat} (alignment : Alignment left right cost) :
    (left.toFinset \ right.toFinset).card ≤ cost := by
  induction alignment with
  | nil => simp
  | @keep token left right cost _ ih =>
    simpa only [List.toFinset_cons] using
      (Finset.card_le_card (insert_sdiff_insert_subset token left.toFinset right.toFinset)).trans ih
  | @delete token left right cost _ ih =>
    simp only [List.toFinset_cons]
    exact (Finset.card_le_card (insert_sdiff_subset token left.toFinset right.toFinset)).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1))
  | @insert token left right cost _ ih =>
    simp only [List.toFinset_cons]
    exact ((Finset.card_le_card (sdiff_insert_subset token left.toFinset right.toFinset)).trans ih).trans
      (Nat.le_add_right _ _)
  | @substitute before after left right cost _ ih =>
    simp only [List.toFinset_cons]
    exact (Finset.card_le_card
      ((sdiff_insert_subset after (@Insert.insert Token (Finset Token) _ before left.toFinset) right.toFinset).trans
        (insert_sdiff_subset before left.toFinset right.toFinset))).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1))

theorem Alignment.gained_le {Token : Type*} [DecidableEq Token]
    {left right : List Token} {cost : Nat} (alignment : Alignment left right cost) :
    (right.toFinset \ left.toFinset).card ≤ cost := alignment.symm.lost_le

/-- A fixed registry is applied to both texts. Filtering unknown contexts
cannot increase the number of distinct registered tokens lost to edits. -/
theorem Alignment.filtered_lost_le {Token : Type*} [DecidableEq Token]
    (known : Token → Prop) [DecidablePred known]
    {left right : List Token} {cost : Nat} (alignment : Alignment left right cost) :
    ((left.toFinset.filter known) \ (right.toFinset.filter known)).card ≤ cost := by
  apply (Finset.card_le_card _).trans alignment.lost_le
  intro value member
  obtain ⟨present, absent⟩ := Finset.mem_sdiff.mp member
  obtain ⟨original, registered⟩ := Finset.mem_filter.mp present
  exact Finset.mem_sdiff.mpr ⟨original, fun seen => absent (Finset.mem_filter.mpr ⟨seen, registered⟩)⟩

theorem Alignment.filtered_gained_le {Token : Type*} [DecidableEq Token]
    (known : Token → Prop) [DecidablePred known]
    {left right : List Token} {cost : Nat} (alignment : Alignment left right cost) :
    ((right.toFinset.filter known) \ (left.toFinset.filter known)).card ≤ cost :=
  alignment.symm.filtered_lost_le known

end Stochastic.WatermarkEdits
