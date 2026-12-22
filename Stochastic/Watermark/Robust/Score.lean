-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Robust.Edits
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
@[expose] public section

namespace Stochastic.WatermarkEdits
open scoped BigOperators

def admitted {Token : Type*} [DecidableEq Token] (known : Token → Prop) [DecidablePred known]
    (tokens : List Token) : Finset Token := tokens.toFinset.filter known

/-- A registered distinct-token statistic. Unknown tokens are erasures and
duplicate tokens contribute once, just as in the registry-based detector. -/
def score {Token : Type*} [DecidableEq Token] (known : Token → Prop) [DecidablePred known]
    (weight : Token → ℚ) (tokens : List Token) : ℚ := ∑ token ∈ admitted known tokens, weight token

theorem score_nonnegative {Token : Type*} [DecidableEq Token]
    (known : Token → Prop) [DecidablePred known] (weight : Token → ℚ)
    (nonnegative : ∀ token, 0 ≤ weight token) (tokens : List Token) : 0 ≤ score known weight tokens :=
  Finset.sum_nonneg (fun token _ => nonnegative token)

theorem Alignment.count_le {Token : Type*} [DecidableEq Token]
    (known : Token → Prop) [DecidablePred known]
    {left right : List Token} {cost : Nat} (alignment : Alignment left right cost) :
    (admitted known right).card ≤ (admitted known left).card + cost := by
  have subset : admitted known right ⊆ admitted known left ∪ (admitted known right \ admitted known left) := by
    intro token member
    by_cases previous : token ∈ admitted known left
    · exact Finset.mem_union_left _ previous
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨member, previous⟩)
  exact (Finset.card_le_card subset).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (alignment.filtered_gained_le known) _))

/-- Every bounded edit script changes the score by at most bound*cost. The
bound counts distinct registered tokens, permits substitutions and arbitrary
insertions/deletions, and makes no independence assumption about an editor. -/
theorem Alignment.score_le {Token : Type*} [DecidableEq Token]
    (known : Token → Prop) [DecidablePred known] (weight : Token → ℚ)
    (nonnegative : ∀ token, 0 ≤ weight token) (bound : ℚ) (bound_nonnegative : 0 ≤ bound)
    (bounded : ∀ token, weight token ≤ bound)
    {left right : List Token} {cost : Nat} (alignment : Alignment left right cost) :
    score known weight left ≤ score known weight right + bound * cost := by
  let before := admitted known left
  let after := admitted known right
  have decomposition : score known weight left =
      (∑ token ∈ before \ after, weight token) + ∑ token ∈ before ∩ after, weight token := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter before after), Finset.sdiff_union_inter]
    rfl
  have retained : (∑ token ∈ before ∩ after, weight token) ≤ score known weight right :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun token _ _ => nonnegative token)
  have lost : (∑ token ∈ before \ after, weight token) ≤ bound * cost := by
    calc
      _ ≤ ∑ _token ∈ before \ after, bound := Finset.sum_le_sum (fun token _ => bounded token)
      _ = bound * (before \ after).card := by simp [mul_comm]
      _ ≤ bound * cost := mul_le_mul_of_nonneg_left
        (by exact_mod_cast alignment.filtered_lost_le known) bound_nonnegative
  rw [decomposition]
  linarith

theorem Alignment.score_abs_sub_le {Token : Type*} [DecidableEq Token]
    (known : Token → Prop) [DecidablePred known] (weight : Token → ℚ)
    (nonnegative : ∀ token, 0 ≤ weight token) (bound : ℚ) (bound_nonnegative : 0 ≤ bound)
    (bounded : ∀ token, weight token ≤ bound)
    {left right : List Token} {cost : Nat} (alignment : Alignment left right cost) :
    |score known weight left - score known weight right| ≤ bound * cost := by
  apply abs_le.mpr
  constructor
  · have reverse := alignment.symm.score_le known weight nonnegative bound bound_nonnegative bounded
    linarith
  · have forward := alignment.score_le known weight nonnegative bound bound_nonnegative bounded
    linarith

end Stochastic.WatermarkEdits
