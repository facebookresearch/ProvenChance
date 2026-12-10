-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Preparation
@[expose] public section
namespace Stochastic.FiniteCoupling
open MeasureTheory
open scoped ENNReal

structure Matching {N : Nat} (rows : Fin N → Speculative.Mass N) (metric : Metric N) (rate : ℚ)
    (a b : Fin N) where
  coupling : Joint (rows a) (rows b)
  contract : coupling.cost metric.distance≤rate*metric.distance a b

/-- Lookup returns the first admitted matching edge and transports its checked
marginals to the requested endpoints. Missing edges remain `none`. -/
def lookup {N : Nat} {rows : Fin N → Speculative.Mass N} {metric : Metric N} {rate : ℚ}
    (a b : Fin N) : List (Edge rows metric rate) → Option (Matching rows metric rate a b)
  | [] => none
  | entry::rest =>
    if ha : entry.start=a then
      if hb : entry.finish=b then
        some ⟨ha ▸ hb ▸ entry.coupling,by subst a; subst b; exact entry.contract⟩
      else lookup a b rest
    else lookup a b rest

def graphEdge {N : Nat} {rows : Fin N → Speculative.Mass N} {metric : Metric N} {rate : ℚ}
    (edges : List (Edge rows metric rate)) (a b : Fin N) : Prop := (lookup a b edges).isSome

instance {N : Nat} {rows : Fin N → Speculative.Mass N} {metric : Metric N} {rate : ℚ}
    (edges : List (Edge rows metric rate)) : DecidableRel (graphEdge edges) :=
  fun _ _ => inferInstanceAs (Decidable ((lookup _ _ edges).isSome=true))

def localCouplings {N : Nat} {rows : Fin N → Speculative.Mass N} {metric : Metric N} {rate : ℚ}
    (edges : List (Edge rows metric rate)) : LocalCouplings rows (graphEdge edges) metric.distance rate where
  joint := fun a b permitted => ((lookup a b edges).get permitted).coupling
  contract := fun a b permitted => ((lookup a b edges).get permitted).contract

/-- A prepared sparse finite chain carries exact row laws and metric/path
certificates. Every stored path is verified before sampling is available. -/
structure PathPlan (N : Nat) where
  rows : Fin N → Speculative.Mass N
  metric : Metric N
  rate : ℚ
  rate_nonnegative : 0 ≤ rate
  rate_contracting : rate < 1
  edges : List (Edge rows metric rate)
  paths : ∀ a b, Path (graphEdge edges) a b
  shortest : ∀ a b, (paths a b).length metric.distance=metric.distance a b
  positive : 0 < N
  states_limit : N ≤ 256
  edges_limit : edges.length ≤ 4096
  edge_work_limit : N*N*edges.length ≤ 1048576
  path_work_limit : N*N*N ≤ 1048576

/-- Resource checks precede traversal. This API rejects missing edges, invalid
endpoints and non-shortest paths rather than assuming a global contraction. -/
def PathPlan.prepare {N : Nat} (rows : Fin N → Speculative.Mass N) (metric : Metric N) (rate : ℚ)
    (edges : List (Edge rows metric rate)) (steps : Vector (Vector (List (Fin N)) N) N) : Option (PathPlan N) :=
  if profile : 0 < N ∧ N ≤ 256 ∧ edges.length ≤ 4096 ∧ N*N*edges.length ≤ 1048576 ∧ N*N*N ≤ 1048576 then
    if hr : 0 ≤ rate ∧ rate < 1 then
      if ∀ a b : Fin N, (steps[a.val][b.val]).length ≤ N then
        let checked := fun a b : Fin N => Path.prepareShortest (edge := graphEdge edges) metric a b steps[a.val][b.val]
        if accepted : ∀ a b : Fin N, (checked a b).isSome then
          some ⟨rows,metric,rate,hr.1,hr.2,edges,
            (fun a b => ((checked a b).get (accepted a b)).val),
            (fun a b => ((checked a b).get (accepted a b)).property),
            profile.1,profile.2.1,profile.2.2.1,profile.2.2.2.1,profile.2.2.2.2⟩
        else none
      else none
    else none
  else none

/-- Every admitted input yields the exponential all-event bound for the exact
iterated transition matrix; the contraction premises came from its checks. -/
theorem PathPlan.approximation {N : Nat} (plan : PathPlan N) (n : Nat) (a b : Fin N) :
    LawApproximation (iterate plan.rows n (Speculative.Mass.pure a)).pmf
      (iterate plan.rows n (Speculative.Mass.pure b)).pmf 1
      (ENNReal.ofReal ((plan.rate^n*plan.metric.distance a b : ℚ) : ℝ)) :=
  path_iteration_approximation (localCouplings plan.edges) plan.metric.self plan.metric.triangle
    plan.paths plan.shortest plan.rate_nonnegative plan.metric.nonnegative plan.metric.separated n a b

theorem PathPlan.total_variation {N : Nat} (plan : PathPlan N) (n : Nat) (a b : Fin N) :
    tvDist (iterate plan.rows n (Speculative.Mass.pure a)).pmf.toMeasure
      (iterate plan.rows n (Speculative.Mass.pure b)).pmf.toMeasure/2 ≤ ((plan.rate^n*plan.metric.distance a b : ℚ) : ℝ) :=
  path_iteration_tv (localCouplings plan.edges) plan.metric.self plan.metric.triangle
    plan.paths plan.shortest plan.rate_nonnegative plan.metric.nonnegative plan.metric.separated n a b

end Stochastic.FiniteCoupling
