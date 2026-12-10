-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Plan
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators

/-- Exact transition rows are admitted without silently renormalizing data. -/
def prepareRows {N : Nat} (values : Vector (Vector ℚ N) N) : Option (Fin N → Speculative.Mass N) :=
  if h : ∀ a : Fin N, (∀ b : Fin N, 0 ≤ values[a.val][b.val]) ∧
      (∑ b : Fin N, values[a.val][b.val])=1 then
    some (fun a => ⟨values[a.val],(h a).1,(h a).2⟩)
  else none

structure RawEdge (N : Nat) where
  start : Nat
  finish : Nat
  weights : Vector (Vector ℚ N) N

/-- Invalid endpoint numbers are rejected before inspecting a coupling matrix. -/
def RawEdge.prepare {N : Nat} (rows : Fin N → Speculative.Mass N) (metric : Metric N) (rate : ℚ)
    (edge : RawEdge N) : Option (Edge rows metric rate) :=
  if h : edge.start<N ∧ edge.finish<N then
    Edge.prepare rows metric rate ⟨edge.start,h.1⟩ ⟨edge.finish,h.2⟩ edge.weights
  else none

/-- Raw-data preparation checks resource limits first, then exact row masses,
metric data, sparse marginal/contraction matrices and every supplied shortest
path. Sampling is available only after all of these checks have succeeded. -/
def PathPlan.prepareData {N : Nat} (rows : Vector (Vector ℚ N) N)
    (metric : Vector (Vector ℚ N) N) (rate : ℚ) (edges : List (RawEdge N))
    (steps : Vector (Vector (List Nat) N) N) : Option (PathPlan N) := do
  if ¬(0<N ∧ N≤256 ∧ edges.length≤4096 ∧ N*N*edges.length≤1048576 ∧ N*N*N≤1048576) then
    none
  else if ¬(∀ a b : Fin N, (steps[a.val][b.val]).length≤N) then
    none
  else
    if bounded : ∀ a b : Fin N, ∀ state ∈ steps[a.val][b.val], state<N then
      let typedSteps := Vector.ofFn (fun a : Fin N => Vector.ofFn (fun b : Fin N =>
        (steps[a.val][b.val]).attach.map (fun state => (⟨state.val,bounded a b state.val state.property⟩ : Fin N))))
      let checkedRows ← prepareRows rows
      let checkedMetric ← Metric.prepare metric
      let checkedEdges ← edges.mapM (RawEdge.prepare checkedRows checkedMetric rate)
      PathPlan.prepare checkedRows checkedMetric rate checkedEdges typedSteps
    else none

end Stochastic.FiniteCoupling
