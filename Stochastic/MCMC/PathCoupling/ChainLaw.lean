-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Faithful
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators ENNReal

/-- The executable rational coupled-matrix update is exactly the transition
PMF bind, with both row marginals already proved by `advance`. -/
theorem advance_pmf {N : Nat} {left right : Speculative.Mass N} (initial : Joint left right)
    (rows : Fin N → Speculative.Mass N) (transitions : ∀ a b, Joint (rows a) (rows b)) :
    (advance initial rows transitions).pmf=initial.pmf.bind (fun pair => (transitions pair.1 pair.2).pmf) := by
  apply PMF.ext
  intro pair
  rw [Joint.pmf_apply,PMF.bind_apply,tsum_fintype]
  change ENNReal.ofReal ((∑ old : Fin N × Fin N,
    initial.weight old.1 old.2*(transitions old.1 old.2).weight pair.1 pair.2 : ℚ) : ℝ)=_
  rw [Rat.cast_sum,ENNReal.ofReal_sum_of_nonneg (fun old _ => by
    exact_mod_cast mul_nonneg (initial.nonnegative old.1 old.2)
      ((transitions old.1 old.2).nonnegative pair.1 pair.2))]
  apply Finset.sum_congr rfl
  intro old _
  rw [Joint.pmf_apply,Joint.pmf_apply,Rat.cast_mul]
  exact ENNReal.ofReal_mul (by exact_mod_cast initial.nonnegative old.1 old.2)

theorem iterateJoint_pmf {N : Nat} {left right : Speculative.Mass N} (plan : PathPlan N)
    (initial : Joint left right) (n : Nat) :
    (iterateJoint plan initial (n+1)).pmf=(iterateJoint plan initial n).pmf.bind
      (fun pair => (plan.coupling pair.1 pair.2).pmf) :=
  advance_pmf _ plan.rows plan.coupling

/-- Exact nonmeeting mass, computed from the actual coupled distribution. -/
def Joint.nonmeeting {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right) : ℚ :=
  ∑ a : Fin N, ∑ b : Fin N, if a≠b then joint.weight a b else 0

theorem Joint.nonmeeting_nonnegative {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right) :
    0≤joint.nonmeeting := by
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split_ifs
  · exact joint.nonnegative a b
  · exact le_rfl

theorem Joint.nonmeeting_le_cost {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right)
    (distance : Fin N → Fin N → ℚ) (nonnegative : ∀ a b, 0≤distance a b)
    (separated : ∀ a b, a≠b → 1≤distance a b) : joint.nonmeeting≤joint.cost distance := by
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases h : a≠b
  · simp only [ite_eq_left h]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (separated a b h) (joint.nonnegative a b)
  · simp only [ite_eq_right h]
    exact mul_nonneg (joint.nonnegative a b) (nonnegative a b)

/-- The meeting tail bound follows from admitted path contraction, rather
than an assumed mixing or meeting-time hypothesis. -/
theorem iterateJoint_nonmeeting {N : Nat} {left right : Speculative.Mass N} (plan : PathPlan N)
    (initial : Joint left right) (n : Nat) :
    (iterateJoint plan initial n).nonmeeting≤plan.rate^n*initial.cost plan.metric.distance :=
  ((iterateJoint plan initial n).nonmeeting_le_cost plan.metric.distance plan.metric.nonnegative plan.metric.separated).trans
    (iterateJoint_cost plan initial n)

end Stochastic.FiniteCoupling
