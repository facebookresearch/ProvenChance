-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.FiniteFejerCounts
@[expose] public section

namespace Stochastic.AffineQuadraticFejer
open ZMod
open scoped BigOperators

theorem finite_natural_selection {N a : Nat} (bound : a < N) (f : Nat → ℂ) :
    (∑ n : Fin N, if n.val = a then f n.val else 0) = f a := by
  let target : Fin N := ⟨a, bound⟩
  have same (n : Fin N) : n.val = a ↔ n = target := by
    change n.val = target.val ↔ n = target
    exact Fin.ext_iff.symm
  simp_rw [same]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- Splitting a finite square into its two oriented diagonals retains the
zero diagonal exactly once. -/
theorem oriented_pair_split {p N : Nat} (f : ZMod p → ℂ) (j k : Fin N) :
    f ((j.val : ZMod p) - (k.val : ZMod p)) =
      (∑ n : Fin N, if j.val = k.val + n.val then f (n.val : ZMod p) else 0) +
      ∑ n : Fin N, if k.val = j.val + n.val ∧ n.val ≠ 0 then f (-(n.val : ZMod p)) else 0 := by
  by_cases order : k.val ≤ j.val
  · have bound : j.val - k.val < N := by omega
    have first (n : Fin N) : j.val = k.val + n.val ↔ n.val = j.val - k.val := by omega
    have second (n : Fin N) : ¬(k.val = j.val + n.val ∧ n.val ≠ 0) := by omega
    simp_rw [first, ite_eq_right (second _)]
    rw [finite_natural_selection bound (fun a => f (a : ZMod p))]
    simp only [Finset.sum_const_zero, add_zero]
    congr 1
    exact (Nat.cast_sub order).symm
  · have reverse : j.val < k.val := by omega
    have bound : k.val - j.val < N := by omega
    have first (n : Fin N) : ¬(j.val = k.val + n.val) := by omega
    have second (n : Fin N) :
        (k.val = j.val + n.val ∧ n.val ≠ 0) ↔ n.val = k.val - j.val := by omega
    simp_rw [ite_eq_right (first _), second]
    rw [finite_natural_selection bound (fun a => f (-(a : ZMod p)))]
    simp only [Finset.sum_const_zero, zero_add]
    congr 1
    rw [Nat.cast_sub reverse.le]
    ring

theorem oriented_diagonal_count {N n : Nat} (bound : n < N) :
    (∑ j : Fin N, ∑ k : Fin N, if j.val = k.val + n then (1 : Nat) else 0) = N - n := by
  rw [Finset.sum_comm]
  simp_rw [finite_value_row]
  have same (k : Fin N) : k.val + n < N ↔ k.val < N - n := by omega
  simp_rw [same]
  exact finite_prefix_count N (N - n) (Nat.sub_le N n)

theorem oriented_diagonal_weight {N n : Nat} (bound : n < N) (z : ℂ) :
    (∑ j : Fin N, ∑ k : Fin N, if j.val = k.val + n then z else 0) = (N - n : Nat) * z := by
  have count := oriented_diagonal_count bound
  have cast_count := congrArg (fun a : Nat => (a : ℂ)) count
  push_cast at cast_count
  rw [← cast_count]
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]

theorem finite_triple_reorder {N : Nat} (f : Fin N → Fin N → Fin N → ℂ) :
    (∑ j : Fin N, ∑ k : Fin N, ∑ n : Fin N, f j k n) =
      ∑ n : Fin N, ∑ j : Fin N, ∑ k : Fin N, f j k n := by
  simp_rw [Finset.sum_comm (f := fun k n => f _ k n)]
  rw [Finset.sum_comm]

/-- Exact triangular weights for an arbitrary function on a cyclic group.
No assumption about wrap-around is needed for this oriented-pair identity. -/
theorem paired_diagonal_sum {p N : Nat} (f : ZMod p → ℂ) (at_zero : f 0 = 0) :
    (∑ j : Fin N, ∑ k : Fin N, f ((j.val : ZMod p) - (k.val : ZMod p))) =
      ∑ n : Fin N, (N - n.val : Nat) * (f (n.val : ZMod p) + f (-(n.val : ZMod p))) := by
  simp_rw [oriented_pair_split f, Finset.sum_add_distrib]
  rw [finite_triple_reorder (fun j k n : Fin N =>
      if j.val = k.val + n.val then f (n.val : ZMod p) else 0),
    finite_triple_reorder (fun j k n : Fin N =>
      if k.val = j.val + n.val ∧ n.val ≠ 0 then f (-(n.val : ZMod p)) else 0),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [oriented_diagonal_weight n.isLt]
  by_cases zero : n.val = 0
  · simp only [zero, Nat.cast_zero, neg_zero, at_zero, mul_zero, add_zero,
      ne_eq, not_true_eq_false, and_false, ite_false, Finset.sum_const_zero]
  · have each (j k : Fin N) :
        (if k.val = j.val + n.val ∧ n.val ≠ 0 then f (-(n.val : ZMod p)) else 0) =
          if k.val = j.val + n.val then f (-(n.val : ZMod p)) else 0 := by
      simp only [ne_eq, zero, not_false_eq_true, and_true]
    simp_rw [each]
    rw [Finset.sum_comm, oriented_diagonal_weight n.isLt]
    ring

end Stochastic.AffineQuadraticFejer
