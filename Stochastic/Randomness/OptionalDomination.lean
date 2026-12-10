-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.LawApproxBind
@[expose] public section

namespace Stochastic.LawApproximation
open scoped BigOperators ENNReal

/-- If every successful atom is dominated by its reference atom, the only
positive all-event excess is the explicit failure mass. -/
theorem optional_domination {α : Type*} [Fintype α] (actual ideal : PMF (Option α))
    (slack : ENNReal) (atoms : ∀ i, actual (some i) ≤ ideal (some i))
    (failure : actual none≤slack) : LawApproximation actual ideal 1 slack := by
  classical
  constructor
  intro event
  simp only [one_mul,PMF.toOuterMeasure_apply,tsum_fintype,Fintype.sum_option]
  have hnone : event.indicator actual none≤slack :=
    (Set.indicator_apply_le (fun _ => le_rfl)).trans failure
  have hsum : (∑ i, event.indicator actual (some i))≤∑ i, event.indicator ideal (some i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : some i∈event
    · simpa only [Set.indicator_of_mem hi] using atoms i
    · simp only [Set.indicator_of_notMem hi,le_refl]
  calc
    _ ≤ slack+(∑ i, event.indicator ideal (some i)) := add_le_add hnone hsum
    _ ≤ (event.indicator ideal none+(∑ i, event.indicator ideal (some i)))+slack := by
      rw [add_comm slack]
      exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl

end Stochastic.LawApproximation
