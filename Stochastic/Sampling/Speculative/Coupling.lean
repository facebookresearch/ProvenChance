-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Mass
@[expose] public section
namespace Stochastic.Speculative
open scoped BigOperators

theorem Pair.targetResidual_zero {M : Nat} (pair : Pair M) (h : pair.residualMass=0)
    (i : Fin M) : pair.targetResidual i=0 := by
  have hi : pair.targetResidual i ≤ ∑ j, pair.targetResidual j :=
    Finset.single_le_sum (fun j _ => pair.targetResidual_nonnegative j) (Finset.mem_univ i)
  rw [pair.targetResidual_sum,h] at hi
  exact le_antisymm hi (pair.targetResidual_nonnegative i)

theorem Pair.draftResidual_zero {M : Nat} (pair : Pair M) (h : pair.residualMass=0)
    (i : Fin M) : pair.draftResidual i=0 := by
  have hi : pair.draftResidual i ≤ ∑ j, pair.draftResidual j :=
    Finset.single_le_sum (fun j _ => pair.draftResidual_nonnegative j) (Finset.mem_univ i)
  rw [pair.draftResidual_sum,h] at hi
  exact le_antisymm hi (pair.draftResidual_nonnegative i)

theorem Pair.equal_of_residual_zero {M : Nat} (pair : Pair M) (h : pair.residualMass=0)
    (i : Fin M) : pair.target.values[i.val]=pair.draft.values[i.val] := by
  have ht := pair.targetResidual_zero h i
  have hq := pair.draftResidual_zero h i
  unfold Pair.targetResidual at ht
  unfold Pair.draftResidual at hq
  linarith

/-- Joint rejection mass. Division by zero is zero, matching the branch
which accepts every draft token when the distributions agree. -/
def Pair.rejectedJoint {M : Nat} (pair : Pair M) (i j : Fin M) : ℚ :=
  pair.draftResidual i*pair.targetResidual j/pair.residualMass

theorem Pair.rejectedJoint_nonnegative {M : Nat} (pair : Pair M) (i j : Fin M) :
    0 ≤ pair.rejectedJoint i j :=
  div_nonneg (mul_nonneg (pair.draftResidual_nonnegative i) (pair.targetResidual_nonnegative j))
    pair.residualMass_nonnegative

theorem Pair.rejected_row {M : Nat} (pair : Pair M) (i : Fin M) :
    ∑ j, pair.rejectedJoint i j = pair.draftResidual i := by
  unfold Pair.rejectedJoint
  rw [← Finset.sum_div,← Finset.mul_sum,pair.targetResidual_sum]
  by_cases hr : pair.residualMass=0
  · rw [hr,pair.draftResidual_zero hr i]
    norm_num
  · exact mul_div_cancel_right₀ _ hr

theorem Pair.rejected_column {M : Nat} (pair : Pair M) (j : Fin M) :
    ∑ i, pair.rejectedJoint i j = pair.targetResidual j := by
  unfold Pair.rejectedJoint
  rw [← Finset.sum_div,← Finset.sum_mul,pair.draftResidual_sum]
  by_cases hr : pair.residualMass=0
  · rw [hr,pair.targetResidual_zero hr j]
    norm_num
  · exact mul_div_cancel_left₀ _ hr

/-- The actual conditional correction has exactly the target marginal. -/
theorem Pair.target_marginal {M : Nat} (pair : Pair M) (j : Fin M) :
    pair.overlap j+(∑ i, pair.rejectedJoint i j) = pair.target.values[j.val] := by
  rw [pair.rejected_column]
  unfold Pair.targetResidual
  ring

theorem Pair.draft_marginal {M : Nat} (pair : Pair M) (i : Fin M) :
    pair.overlap i+(∑ j, pair.rejectedJoint i j) = pair.draft.values[i.val] := by
  rw [pair.rejected_row]
  unfold Pair.draftResidual
  ring

theorem Pair.conditional_accept {M : Nat} (pair : Pair M) (i : Fin M)
    (hr : 0 < pair.residualMass) (hq : 0 < pair.draft.values[i.val]) :
    (pair.conditionalWeights i hr hq).cachedNormalized.weights 0 /
      ((pair.conditionalWeights i hr hq).cachedNormalized.denominator : ℚ) =
        pair.overlap i/pair.draft.values[i.val] := by
  rw [CategoricalDigits.RationalWeights.cachedNormalized_correct,
    CategoricalDigits.RationalWeights.normalized_probability]
  simp_rw [pair.conditionalWeights_value]
  rw [pair.conditionalWeight_sum]
  change (pair.overlap i*pair.residualMass)/(pair.draft.values[i.val]*pair.residualMass) = _
  exact mul_div_mul_right _ _ hr.ne'

theorem Pair.conditional_reject {M : Nat} (pair : Pair M) (i j : Fin M)
    (hr : 0 < pair.residualMass) (hq : 0 < pair.draft.values[i.val]) :
    ((pair.conditionalWeights i hr hq).cachedNormalized.weights j.succ : ℚ) /
      ((pair.conditionalWeights i hr hq).cachedNormalized.denominator : ℚ) =
        pair.rejectedJoint i j/pair.draft.values[i.val] := by
  rw [CategoricalDigits.RationalWeights.cachedNormalized_correct,
    CategoricalDigits.RationalWeights.normalized_probability]
  simp_rw [pair.conditionalWeights_value]
  rw [pair.conditionalWeight_sum]
  change (pair.draftResidual i*pair.targetResidual j)/(pair.draft.values[i.val]*pair.residualMass) = _
  unfold Pair.rejectedJoint
  field_simp

end Stochastic.Speculative
