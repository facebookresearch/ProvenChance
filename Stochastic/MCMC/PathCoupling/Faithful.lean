-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Stationary
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators

/-- Zero expected metric distance forces every off-diagonal joint mass to
vanish. This proves faithfulness from the checked metric contraction. -/
theorem Joint.off_diagonal_zero {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right)
    (distance : Fin N → Fin N → ℚ) (nonnegative : ∀ a b, 0≤distance a b)
    (separated : ∀ a b, a≠b → 1≤distance a b) (zeroCost : joint.cost distance=0)
    (a b : Fin N) (distinct : a≠b) : joint.weight a b=0 := by
  have single : joint.weight a b*distance a b≤joint.cost distance := by
    apply (Finset.single_le_sum (fun y _ => mul_nonneg (joint.nonnegative a y) (nonnegative a y))
      (Finset.mem_univ b)).trans
    exact Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun y _ =>
      mul_nonneg (joint.nonnegative x y) (nonnegative x y))) (Finset.mem_univ a)
  have weight : joint.weight a b≤joint.weight a b*distance a b := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (separated a b distinct) (joint.nonnegative a b)
  exact le_antisymm (by simpa only [zeroCost] using weight.trans single) (joint.nonnegative a b)

/-- After meeting, every checked path coupling is faithful even if the input
contains self-edges or more than one shortest path. -/
theorem PathPlan.coupling_faithful {N : Nat} (plan : PathPlan N) (a x y : Fin N) (distinct : x≠y) :
    (plan.coupling a a).weight x y=0 := by
  apply Joint.off_diagonal_zero _ plan.metric.distance plan.metric.nonnegative plan.metric.separated _ x y distinct
  apply le_antisymm _ ((plan.coupling a a).cost_nonnegative plan.metric.distance plan.metric.nonnegative)
  have h := plan.coupling_contract a a
  simpa only [Metric.distance,plan.metric.self a,mul_zero] using h

/-- The diagonal atom is the exact common transition row; no separate
faithfulness assumption is required by meeting-time applications. -/
theorem PathPlan.coupling_diagonal_weight {N : Nat} (plan : PathPlan N) (a x : Fin N) :
    (plan.coupling a a).weight x x=(plan.rows a).values[x.val] := by
  rw [← (plan.coupling a a).first x]
  symm
  apply Finset.sum_eq_single x
  · intro y _ distinct
    exact plan.coupling_faithful a x y (Ne.symm distinct)
  · intro absent
    exact False.elim (absent (Finset.mem_univ x))

end Stochastic.FiniteCoupling
