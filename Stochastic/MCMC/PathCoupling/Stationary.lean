-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Source
@[expose] public section
namespace Stochastic.FiniteCoupling
open MeasureTheory
open scoped BigOperators ENNReal

/-- Independent exact starting laws provide a concrete initial coupling. -/
def productJoint {N : Nat} (left right : Speculative.Mass N) : Joint left right where
  weight := fun a b => left.values[a.val]*right.values[b.val]
  nonnegative := fun a b => mul_nonneg (left.nonnegative a) (right.nonnegative b)
  first := by intro a; rw [← Finset.mul_sum,right.normalized,mul_one]
  second := by intro b; rw [← Finset.sum_mul,left.normalized,one_mul]

def iterateJoint {N : Nat} {left right : Speculative.Mass N} (plan : PathPlan N) (initial : Joint left right) :
    (n : Nat) → Joint (iterate plan.rows n left) (iterate plan.rows n right)
  | 0 => initial
  | n+1 => advance (iterateJoint plan initial n) plan.rows plan.coupling

theorem iterateJoint_cost {N : Nat} {left right : Speculative.Mass N} (plan : PathPlan N)
    (initial : Joint left right) (n : Nat) :
    (iterateJoint plan initial n).cost plan.metric.distance≤plan.rate^n*initial.cost plan.metric.distance := by
  induction n with
  | zero => exact le_of_eq (by simp only [iterateJoint,pow_zero,one_mul]; rfl)
  | succ n ih =>
    calc
      _ ≤ plan.rate*(iterateJoint plan initial n).cost plan.metric.distance :=
        advance_contract _ plan.rows plan.coupling plan.metric.distance plan.rate plan.coupling_contract
      _ ≤ plan.rate*(plan.rate^n*initial.cost plan.metric.distance) :=
        mul_le_mul_of_nonneg_left ih plan.rate_nonnegative
      _ = _ := by rw [pow_succ]; ring

/-- Stationarity is checked against the actual stored transition matrix. -/
structure StationaryPathPlan (N : Nat) where
  chain : PathPlan N
  target : Speculative.Mass N
  invariant : ∀ b : Fin N, (push target chain.rows).values[b.val]=target.values[b.val]

def StationaryPathPlan.prepare {N : Nat} (plan : PathPlan N) (values : Vector ℚ N) : Option (StationaryPathPlan N) :=
  if h : (∀ b : Fin N, 0≤values[b.val]) ∧ (∑ b : Fin N, values[b.val])=1 then
    let target : Speculative.Mass N := ⟨values,h.1,h.2⟩
    if invariant : ∀ b : Fin N, (push target plan.rows).values[b.val]=target.values[b.val] then
      some ⟨plan,target,invariant⟩
    else none
  else none

theorem StationaryPathPlan.push_law {N : Nat} (plan : StationaryPathPlan N) :
    (push plan.target plan.chain.rows).pmf=plan.target.pmf := by
  apply PMF.ext
  intro b
  simp only [Speculative.Mass.pmf_apply,plan.invariant b]

theorem StationaryPathPlan.iterate_law {N : Nat} (plan : StationaryPathPlan N) (n : Nat) :
    (iterate plan.chain.rows n plan.target).pmf=plan.target.pmf := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_pmf,ih,← push_pmf,plan.push_law]

/-- The certified path contraction now yields mixing to the checked
stationary law, rather than only comparing two deterministic starts. -/
theorem StationaryPathPlan.mixing {N : Nat} (plan : StationaryPathPlan N) (initial : Speculative.Mass N) (n : Nat) :
    LawApproximation (iterate plan.chain.rows n initial).pmf plan.target.pmf 1
      (ENNReal.ofReal ((plan.chain.rate^n*(productJoint initial plan.target).cost plan.chain.metric.distance : ℚ) : ℝ)) := by
  let joint := iterateJoint plan.chain (productJoint initial plan.target) n
  have h := joint.approximation plan.chain.metric.distance plan.chain.metric.nonnegative plan.chain.metric.separated
  rw [plan.iterate_law] at h
  constructor
  intro event
  exact (h.event_bound event).trans (by
    gcongr
    exact_mod_cast iterateJoint_cost plan.chain (productJoint initial plan.target) n)

end Stochastic.FiniteCoupling
