-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.RewardBounds
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
namespace Stochastic.FiniteCoupling
open Filter
open scoped Topology BigOperators

theorem Joint.difference_abs_le {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right)
    (reward : Fin N → ℚ) : |joint.expectedDifference reward| ≤ joint.expectedAbsolute reward := by
  unfold Joint.expectedDifference Joint.expectedAbsolute
  calc
    |∑ a, ∑ b, joint.weight a b*(reward a-reward b)| ≤
      ∑ a, |∑ b, joint.weight a b*(reward a-reward b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |joint.weight a b*(reward a-reward b)| := by
      apply Finset.sum_le_sum
      intro a _
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [abs_mul,abs_of_nonneg (joint.nonnegative a b)]

/-- The invariant vector is exact for every power of its stored transition
matrix, proved from the already checked stationary PMF law. -/
theorem StationaryPathPlan.iterate_values {N : Nat} (plan : StationaryPathPlan N) (n : Nat) (a : Fin N) :
    (iterate plan.chain.rows n plan.target).values[a.val]=plan.target.values[a.val] := by
  have h := congrArg (fun p : PMF (Fin N) => p a) (plan.iterate_law n)
  rw [Speculative.Mass.pmf_apply,Speculative.Mass.pmf_apply] at h
  have equality : (((iterate plan.chain.rows n plan.target).values[a.val] : ℚ) : ℝ)=
      (plan.target.values[a.val] : ℝ) :=
    (ENNReal.ofReal_eq_ofReal_iff (by exact_mod_cast (iterate plan.chain.rows n plan.target).nonnegative a)
      (by exact_mod_cast plan.target.nonnegative a)).mp h
  exact_mod_cast equality

theorem StationaryPathPlan.expectation_invariant {N : Nat} (plan : StationaryPathPlan N)
    (reward : Fin N → ℚ) (n : Nat) :
    finiteExpectation (iterate plan.chain.rows n plan.target) reward=finiteExpectation plan.target reward := by
  unfold finiteExpectation
  apply Finset.sum_congr rfl
  intro a _
  rw [plan.iterate_values n a]

/-- A geometric expectation error bound is derived from the admitted exact
stationary vector, metric, sparse edge couplings and shortest paths. -/
theorem StationaryPathPlan.expectation_error {N : Nat} (plan : StationaryPathPlan N)
    (initial : Speculative.Mass N) (reward : Fin N → ℚ) (n : Nat) :
    |finiteExpectation (iterate plan.chain.rows n initial) reward-finiteExpectation plan.target reward| ≤
      2*rewardEnvelope reward*(plan.chain.rate^n*(productJoint initial plan.target).cost plan.chain.metric.distance) := by
  let joint := iterateJoint plan.chain (productJoint initial plan.target) n
  have he : joint.expectedDifference reward=
      finiteExpectation (iterate plan.chain.rows n initial) reward-finiteExpectation plan.target reward := by
    rw [Joint.expectedDifference_eq,plan.expectation_invariant]
  rw [← he]
  exact ((joint.difference_abs_le reward).trans (joint.expectedAbsolute_le reward)).trans
    (mul_le_mul_of_nonneg_left (iterateJoint_nonmeeting plan.chain _ n)
      (mul_nonneg (by norm_num) (rewardEnvelope_nonnegative reward)))

/-- Finite-chain expectations converge to the checked stationary expectation
without a separate convergence premise. -/
theorem StationaryPathPlan.expectation_tendsto {N : Nat} (plan : StationaryPathPlan N)
    (initial : Speculative.Mass N) (reward : Fin N → ℚ) :
    Tendsto (fun n => (finiteExpectation (iterate plan.chain.rows n initial) reward : ℝ)) atTop
      (𝓝 (finiteExpectation plan.target reward : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ plan.chain.rate := by exact_mod_cast plan.chain.rate_nonnegative
  have hr1 : (plan.chain.rate : ℝ) < 1 := by exact_mod_cast plan.chain.rate_contracting
  let c : ℝ := (2*rewardEnvelope reward*(productJoint initial plan.target).cost plan.chain.metric.distance : ℚ)
  have limit : Tendsto (fun n => c*(plan.chain.rate : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm (a := fun n => c*(plan.chain.rate : ℝ)^n) _ limit
  intro n
  have h := Rat.cast_le (K := ℝ).mpr (plan.expectation_error initial reward n)
  push_cast at h
  change |(finiteExpectation (iterate plan.chain.rows n initial) reward : ℝ)-
    (finiteExpectation plan.target reward : ℝ)| ≤ c*(plan.chain.rate : ℝ)^n
  convert h using 1
  dsimp [c]
  push_cast
  ring

end Stochastic.FiniteCoupling
