-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.Plan
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
@[expose] public section
namespace Stochastic.FiniteCoupling
open MeasureTheory
open scoped BigOperators

/-- A computed finite bound for all stored exact rational rewards. -/
def rewardEnvelope {N : Nat} (reward : Fin N → ℚ) : ℚ := ∑ a, |reward a|

theorem rewardEnvelope_nonnegative {N : Nat} (reward : Fin N → ℚ) : 0 ≤ rewardEnvelope reward :=
  Finset.sum_nonneg (fun a _ => abs_nonneg (reward a))

theorem reward_abs_le_envelope {N : Nat} (reward : Fin N → ℚ) (a : Fin N) :
    |reward a| ≤ rewardEnvelope reward :=
  Finset.single_le_sum (fun b _ => abs_nonneg (reward b)) (Finset.mem_univ a)

def Joint.expectedAbsolute {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right)
    (reward : Fin N → ℚ) : ℚ := ∑ a, ∑ b, joint.weight a b*|reward a-reward b|

/-- Only nonmeeting pairs contribute, with their probability taken from the
actual exact joint matrix. No meeting-tail assumption is introduced. -/
theorem Joint.expectedAbsolute_le {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right)
    (reward : Fin N → ℚ) : joint.expectedAbsolute reward ≤ 2*rewardEnvelope reward*joint.nonmeeting := by
  unfold Joint.expectedAbsolute Joint.nonmeeting
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  by_cases h : a=b
  · simp only [h,sub_self,abs_zero,mul_zero,ne_eq,not_true_eq_false,ite_false]
    exact le_rfl
  · simp only [ne_eq,h,not_false_eq_true,ite_true]
    have bound : |reward a-reward b| ≤ 2*rewardEnvelope reward :=
      (abs_sub (reward a) (reward b)).trans (by
        have ha := reward_abs_le_envelope reward a
        have hb := reward_abs_le_envelope reward b
        linarith)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left bound (joint.nonnegative a b)

/-- The geometric absolute-correction bound is derived from the prepared
path-coupling certificate and finite reward data. -/
theorem lagged_absolute_geometric {N : Nat} (plan : PathPlan N) (initial : Speculative.Mass N)
    (reward : Fin N → ℚ) (n : Nat) :
    (laggedJoint plan initial n).expectedAbsolute reward ≤
      2*rewardEnvelope reward*(plan.rate^n*(productJoint (push initial plan.rows) initial).cost plan.metric.distance) :=
  ((laggedJoint plan initial n).expectedAbsolute_le reward).trans
    (mul_le_mul_of_nonneg_left (iterateJoint_nonmeeting plan _ n)
      (mul_nonneg (by norm_num) (rewardEnvelope_nonnegative reward)))

/-- The exact matrix reward is its real-valued PMF integral. -/
theorem Joint.integral_difference {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right)
    (reward : Fin N → ℚ) :
    (∫ pair, ((reward pair.1-reward pair.2 : ℚ) : ℝ) ∂joint.pmf.toMeasure)=
      (joint.expectedDifference reward : ℝ) := by
  rw [PMF.integral_eq_sum,Fintype.sum_prod_type]
  unfold Joint.expectedDifference
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Joint.pmf_apply,ENNReal.toReal_ofReal (by exact_mod_cast joint.nonnegative a b),smul_eq_mul,Rat.cast_mul]

/-- The same finite matrix gives the integrable absolute correction moment. -/
theorem Joint.integral_absolute {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right)
    (reward : Fin N → ℚ) :
    (∫ pair, |((reward pair.1-reward pair.2 : ℚ) : ℝ)| ∂joint.pmf.toMeasure)=
      (joint.expectedAbsolute reward : ℝ) := by
  rw [PMF.integral_eq_sum,Fintype.sum_prod_type]
  unfold Joint.expectedAbsolute
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Joint.pmf_apply,ENNReal.toReal_ofReal (by exact_mod_cast joint.nonnegative a b),smul_eq_mul,Rat.cast_mul,Rat.cast_abs]

end Stochastic.FiniteCoupling
