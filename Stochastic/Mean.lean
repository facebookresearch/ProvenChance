-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Program
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# An arithmetic-polymorphic empirical mean estimator

Control flow and arithmetic order are shared by all interpretations. The
interface does not assume associativity or exact arithmetic for `Float`.
-/

namespace Stochastic

universe u v

open scoped BigOperators

/-- The operations used by the estimator, without unproved algebraic laws. -/
structure MeanOps (α : Type u) where
  zero : α
  add : α → α → α
  divideByNat : α → Nat → α

namespace MeanOps

/-- Exact executable arithmetic. -/
def rational : MeanOps ℚ where
  zero := 0
  add := (· + ·)
  divideByNat x n := x / (n : ℚ)

/-- IEEE floating-point arithmetic. No field laws are asserted. -/
def floating : MeanOps Float where
  zero := 0.0
  add := (· + ·)
  divideByNat x n := x / n.toFloat

/-- An arithmetic transformation that preserves the operations used by the
estimator. Floating-point approximation does not satisfy this specification. -/
structure Hom {α : Type u} {β : Type v} (source : MeanOps α) (target : MeanOps β)
    (f : α → β) : Prop where
  map_zero : f source.zero = target.zero
  map_add : ∀ a b, f (source.add a b) = target.add (f a) (f b)
  map_divide : ∀ a n, f (source.divideByNat a n) = target.divideByNat (f a) n

end MeanOps

/-- Exact population mean for rational input data. -/
def rationalPopulationMean {m : Nat} (data : Fin m → ℚ) : ℚ :=
  (∑ i, data i) / (m : ℚ)

/-- Exact population variance for rational input data. -/
def rationalPopulationVariance {m : Nat} (data : Fin m → ℚ) : ℚ :=
  let center := rationalPopulationMean data
  rationalPopulationMean (fun i => (data i - center) ^ 2)

/-- A computable, capped ideal deviation bound for rational input data. -/
def rationalDeviationBound {m : Nat} (data : Fin m → ℚ) (n : Nat) (ε : ℚ) : ℚ :=
  min 1 (rationalPopulationVariance data / ((n : ℚ) * ε ^ 2))

/-- Sample with replacement from a nonempty dataset, then divide the streaming
sum by a positive sample count. -/
def sampleMean {α : Type u} (ops : MeanOps α) (n : Nat) (_hn : 0 < n)
    (m : Nat) (hm : 0 < m) (data : Fin m → α) : Program α :=
  (Program.foldSamples n (Program.uniform m hm)
    (fun total i => ops.add total (data i)) ops.zero).map (fun total => ops.divideByNat total n)

/-- Arithmetic-preserving transformations commute with the actual estimator
program, not just with a separately defined mathematical formula. -/
theorem sampleMean_map {α : Type u} {β : Type v} (source : MeanOps α) (target : MeanOps β)
    (f : α → β) (h : MeanOps.Hom source target f)
    (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m) (data : Fin m → α) :
    (sampleMean source n hn m hm data).map f = sampleMean target n hn m hm (f ∘ data) := by
  unfold sampleMean
  rw [Program.map_comp]
  have hdiv : (f ∘ fun total => source.divideByNat total n) =
      (fun total => target.divideByNat total n) ∘ f := funext (fun total => h.map_divide total n)
  rw [hdiv, ← Program.map_comp]
  rw [Program.foldSamples_map n (Program.uniform m hm)
    (fun total i => source.add total (data i))
    (fun total i => target.add total (f (data i))) f
    (fun total i => h.map_add total (data i)) source.zero, h.map_zero]
  rfl

/-- A nonempty array, suitable for the executable backend. -/
structure Dataset (α : Type u) where
  values : Array α
  nonempty : 0 < values.size

namespace Dataset

def get {α : Type u} (data : Dataset α) (i : Fin data.values.size) : α := data.values[i]

/-- Execute the same estimator on an array-backed dataset. -/
def estimate {α : Type u} (data : Dataset α) (ops : MeanOps α) (n : Nat) (hn : 0 < n) :
    Program α :=
  sampleMean ops n hn data.values.size data.nonempty data.get

end Dataset

end Stochastic
