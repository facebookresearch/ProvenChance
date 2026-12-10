-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Mixing
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators

/-- Exact finite metric data, with a unit lower bound on distinct states. -/
structure Metric (N : Nat) where
  values : Vector (Vector ℚ N) N
  nonnegative : ∀ a b : Fin N, 0 ≤ values[a.val][b.val]
  self : ∀ a : Fin N, values[a.val][a.val]=0
  symmetric : ∀ a b : Fin N, values[a.val][b.val]=values[b.val][a.val]
  triangle : ∀ a b c : Fin N, values[a.val][c.val]≤values[a.val][b.val]+values[b.val][c.val]
  separated : ∀ a b : Fin N, a ≠ b → 1 ≤ values[a.val][b.val]

def Metric.distance {N : Nat} (metric : Metric N) (a b : Fin N) : ℚ := metric.values[a.val][b.val]

/-- The admission test checks exact rational inequalities, including every
triangle; invalid distance data never become proof hypotheses. -/
def Metric.prepare {N : Nat} (values : Vector (Vector ℚ N) N) : Option (Metric N) :=
  if h : (∀ a b : Fin N, 0 ≤ values[a.val][b.val]) ∧
      (∀ a : Fin N, values[a.val][a.val]=0) ∧
      (∀ a b : Fin N, values[a.val][b.val]=values[b.val][a.val]) ∧
      (∀ a b c : Fin N, values[a.val][c.val]≤values[a.val][b.val]+values[b.val][c.val]) ∧
      (∀ a b : Fin N, a ≠ b → 1 ≤ values[a.val][b.val]) then
    some ⟨values,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  else none

/-- A coupling matrix is admitted only with both exact declared marginals. -/
def Joint.prepare {N : Nat} (left right : Speculative.Mass N)
    (values : Vector (Vector ℚ N) N) : Option (Joint left right) :=
  if h : (∀ a b : Fin N, 0 ≤ values[a.val][b.val]) ∧
      (∀ a : Fin N, ∑ b : Fin N, values[a.val][b.val]=left.values[a.val]) ∧
      (∀ b : Fin N, ∑ a : Fin N, values[a.val][b.val]=right.values[b.val]) then
    some ⟨fun a b => values[a.val][b.val],h.1,h.2.1,h.2.2⟩
  else none

/-- Graph edges carry individually checked coupling matrices. Sparse edge
storage permits distinct couplings without materializing an N^4 tensor. -/
structure Edge {N : Nat} (rows : Fin N → Speculative.Mass N) (metric : Metric N) (rate : ℚ) where
  start : Fin N
  finish : Fin N
  coupling : Joint (rows start) (rows finish)
  contract : coupling.cost metric.distance≤rate*metric.distance start finish

def Edge.prepare {N : Nat} (rows : Fin N → Speculative.Mass N) (metric : Metric N) (rate : ℚ)
    (start finish : Fin N) (weights : Vector (Vector ℚ N) N) : Option (Edge rows metric rate) :=
  match Joint.prepare (rows start) (rows finish) weights with
  | none => none
  | some joint =>
    if h : joint.cost metric.distance≤rate*metric.distance start finish then some ⟨start,finish,joint,h⟩ else none

/-- A typed path is checked from its supplied graph edges; endpoints are
verified exactly before any contraction theorem is available. -/
def Path.prepare {N : Nat} {edge : Fin N → Fin N → Prop} [DecidableRel edge]
    (target : Fin N) : (start : Fin N) → List (Fin N) → Option (Path edge start target)
  | start,[] => if h : start=target then some (h ▸ Path.nil start) else none
  | start,next::rest =>
    if permitted : edge start next then
      (Path.prepare target next rest).map (fun path => Path.cons permitted path)
    else none

/-- The supplied path is admitted as shortest only after its exact length
matches the certified metric distance. -/
def Path.prepareShortest {N : Nat} {edge : Fin N → Fin N → Prop} [DecidableRel edge]
    (metric : Metric N) (start finish : Fin N) (steps : List (Fin N)) :
    Option {path : Path edge start finish // path.length metric.distance=metric.distance start finish} :=
  match Path.prepare finish start steps with
  | none => none
  | some path => if h : path.length metric.distance=metric.distance start finish then some ⟨path,h⟩ else none

end Stochastic.FiniteCoupling
