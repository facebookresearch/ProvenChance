-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Stationary
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators

/-- Exact finite expectation uses the same rational masses as the runtime
transition matrix and reward vector. -/
def finiteExpectation {N : Nat} (mass : Speculative.Mass N) (reward : Fin N → ℚ) : ℚ :=
  ∑ a, mass.values[a.val]*reward a

def Joint.expectedDifference {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right)
    (reward : Fin N → ℚ) : ℚ := ∑ a, ∑ b, joint.weight a b*(reward a-reward b)

/-- Coupled rewards telescope because the actual joint matrices have both
marginals, not because the two trajectories are assumed independent. -/
theorem Joint.expectedDifference_eq {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right)
    (reward : Fin N → ℚ) : joint.expectedDifference reward=
      finiteExpectation left reward-finiteExpectation right reward := by
  unfold Joint.expectedDifference finiteExpectation
  simp only [mul_sub,Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul,joint.first]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul,joint.second]

theorem iterate_shift {N : Nat} (rows : Fin N → Speculative.Mass N) (initial : Speculative.Mass N) (n : Nat) :
    iterate rows n (push initial rows)=iterate rows (n+1) initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change push (iterate rows n (push initial rows)) rows=push (iterate rows (n+1) initial) rows
    rw [ih]

/-- At lag one, the left chain starts after one transition and the right
chain starts at time zero from the same initial distribution. -/
def laggedJoint {N : Nat} (plan : PathPlan N) (initial : Speculative.Mass N) (n : Nat) :
    Joint (iterate plan.rows n (push initial plan.rows)) (iterate plan.rows n initial) :=
  iterateJoint plan (productJoint (push initial plan.rows) initial) n

theorem laggedJoint_difference {N : Nat} (plan : PathPlan N) (initial : Speculative.Mass N)
    (reward : Fin N → ℚ) (n : Nat) :
    (laggedJoint plan initial n).expectedDifference reward=
      finiteExpectation (iterate plan.rows (n+1) initial) reward-finiteExpectation (iterate plan.rows n initial) reward := by
  rw [Joint.expectedDifference_eq,iterate_shift]

/-- This is the finite expectation identity underlying the lagged unbiased
estimator, with all terms linked to the same coupled transition matrices. -/
theorem lagged_telescope {N : Nat} (plan : PathPlan N) (initial : Speculative.Mass N)
    (reward : Fin N → ℚ) (n : Nat) :
    finiteExpectation initial reward+∑ i ∈ Finset.range n, (laggedJoint plan initial i).expectedDifference reward=
      finiteExpectation (iterate plan.rows n initial) reward := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,add_zero,iterate]
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc,ih,laggedJoint_difference]
    ring

end Stochastic.FiniteCoupling
