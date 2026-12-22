-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega
@[expose] public section

namespace Stochastic.SeedCapacity
open scoped BigOperators

/-- A weighted finite Gram pairing. The capacity result does not require
strictly positive weights or uniformity of the finite seed law. -/
def gram {Ω : Type*} [Fintype Ω] (weight : Ω → ℝ) (x y : Ω → ℝ) : ℝ :=
  ∑ seed, weight seed * x seed * y seed

theorem gram_sum_left {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (weight : Ω → ℝ) (coefficient : ι → ℝ) (vector : ι → Ω → ℝ) (y : Ω → ℝ) :
    gram weight (fun seed => ∑ i, coefficient i * vector i seed) y =
      ∑ i, coefficient i * gram weight (vector i) y := by
  change (∑ seed, weight seed * (∑ i, coefficient i * vector i seed) * y seed) = _
  calc
    _ = ∑ seed, ∑ i, weight seed * (coefficient i * vector i seed) * y seed := by
      apply Finset.sum_congr rfl
      intro seed _
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ seed, weight seed * (coefficient i * vector i seed) * y seed :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [gram, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro seed _
      ring

/-- Nondegenerate orthogonal seed observables are linearly independent.
Zero-probability seeds are permitted. -/
theorem linearIndependent_of_gram {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (weight : Ω → ℝ) (vector : ι → Ω → ℝ)
    (orthogonal : ∀ i j, i ≠ j → gram weight (vector i) (vector j) = 0)
    (nondegenerate : ∀ i, gram weight (vector i) (vector i) ≠ 0) :
    LinearIndependent ℝ vector := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro coefficient relation i
  have pointwise (seed : Ω) : ∑ j, coefficient j * vector j seed = 0 := by
    have evaluated := congrFun relation seed
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using evaluated
  have zero : gram weight (fun seed => ∑ j, coefficient j * vector j seed) (vector i) = 0 := by
    simp [gram, pointwise]
  rw [gram_sum_left] at zero
  have single : (∑ j, coefficient j * gram weight (vector j) (vector i)) =
      coefficient i * gram weight (vector i) (vector i) := by
    apply Finset.sum_eq_single i
    · intro j _ different
      rw [orthogonal j i different, mul_zero]
    · simp
  rw [single] at zero
  exact (mul_eq_zero.mp zero).resolve_right (nondegenerate i)

/-- A finite seed space bounds the number of nondegenerate orthogonal
observables, independently of the distribution assigned to those seeds. -/
theorem card_le_seed_card {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (weight : Ω → ℝ) (vector : ι → Ω → ℝ)
    (orthogonal : ∀ i j, i ≠ j → gram weight (vector i) (vector j) = 0)
    (nondegenerate : ∀ i, gram weight (vector i) (vector i) ≠ 0) :
    Fintype.card ι ≤ Fintype.card Ω := by
  have bound := (linearIndependent_of_gram weight vector orthogonal nondegenerate).fintype_card_le_finrank
  simpa only [Module.finrank_fintype_fun_eq_card] using bound

/-- Adjoin the constant observable to a centered family. -/
def augmented {Ω ι : Type*} (vector : ι → Ω → ℝ) : Option ι → Ω → ℝ
  | none => fun _ => 1
  | some i => vector i

/-- Centering makes the constant observable orthogonal to the family, so
one dimension is consumed before any nonzero-variance output is generated. -/
theorem centered_card_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (weight : Ω → ℝ) (vector : ι → Ω → ℝ)
    (mass : (∑ seed, weight seed) ≠ 0)
    (centered : ∀ i, (∑ seed, weight seed * vector i seed) = 0)
    (orthogonal : ∀ i j, i ≠ j → gram weight (vector i) (vector j) = 0)
    (nondegenerate : ∀ i, gram weight (vector i) (vector i) ≠ 0) :
    Fintype.card ι + 1 ≤ Fintype.card Ω := by
  have pairwise : ∀ i j : Option ι, i ≠ j →
      gram weight (augmented vector i) (augmented vector j) = 0 := by
    intro i j different
    cases i with
    | none =>
        cases j with
        | none => exact False.elim (different rfl)
        | some j => simpa [gram, augmented] using centered j
    | some i =>
        cases j with
        | none => simpa [gram, augmented] using centered i
        | some j => exact orthogonal i j (fun equal => different (congrArg some equal))
  have diagonal : ∀ i : Option ι,
      gram weight (augmented vector i) (augmented vector i) ≠ 0 := by
    intro i
    cases i with
    | none => simpa [gram, augmented] using mass
    | some i => exact nondegenerate i
  have bound := card_le_seed_card weight (augmented vector) pairwise diagonal
  simpa only [Fintype.card_option] using bound

/-- No deterministic finite-seed source can generate an all-time sequence
of centered, nonzero-variance, pairwise uncorrelated real outputs. This is
a finite-dimensional obstruction, not an LIL-rate theorem. -/
theorem no_all_time_uncorrelated {Ω : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (vector : Nat → Ω → ℝ)
    (mass : (∑ seed, weight seed) ≠ 0)
    (centered : ∀ i, (∑ seed, weight seed * vector i seed) = 0)
    (orthogonal : ∀ i j, i ≠ j → gram weight (vector i) (vector j) = 0)
    (nondegenerate : ∀ i, gram weight (vector i) (vector i) ≠ 0) : False := by
  let firstObservables : Fin (Fintype.card Ω) → Ω → ℝ := fun i => vector i.val
  have bound := centered_card_bound weight firstObservables mass
    (fun i => centered i.val)
    (fun i j different => orthogonal i.val j.val (fun equal => different (Fin.ext equal)))
    (fun i => nondegenerate i.val)
  simp only [Fintype.card_fin] at bound
  omega

end Stochastic.SeedCapacity
