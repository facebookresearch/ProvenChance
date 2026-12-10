-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.HutchinsonMoments
@[expose] public section
namespace Stochastic.Hutchinson
open scoped BigOperators

theorem wick_sum_diagonal {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      A p.1 p.2*A q.1 q.2*(if p.1=p.2 ∧ q.1=q.2 then 1 else 0)) = (Matrix.trace A)^2 := by
  simp [Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,ite_and,mul_ite,
    eq_comm,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem wick_sum_equal {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      A p.1 p.2*A q.1 q.2*(if p.1=q.1 ∧ p.2=q.2 then 1 else 0)) =
      ∑ p : Fin n × Fin n, (A p.1 p.2)^2 := by
  simp [Fintype.sum_prod_type,ite_and,mul_ite,eq_comm,pow_two]

theorem wick_sum_swapped {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      A p.1 p.2*A q.1 q.2*(if p.1=q.2 ∧ p.2=q.1 then 1 else 0)) =
      ∑ p : Fin n × Fin n, A p.1 p.2*A p.2 p.1 := by
  simp [Fintype.sum_prod_type,ite_and,mul_ite,eq_comm]

theorem wick_sum_all_equal {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      A p.1 p.2*A q.1 q.2*(if p.1=p.2 ∧ p.2=q.1 ∧ q.1=q.2 then 1 else 0)) =
      ∑ i : Fin n, (A i i)^2 := by
  simp [Fintype.sum_prod_type,ite_and,mul_ite,eq_comm,pow_two]


theorem wick_matrix_sum {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, A p.1 p.2*A q.1 q.2*
      ((if p.1=p.2 ∧ q.1=q.2 then 1 else 0)+(if p.1=q.1 ∧ p.2=q.2 then 1 else 0)+
        (if p.1=q.2 ∧ p.2=q.1 then 1 else 0)-2*(if p.1=p.2 ∧ p.2=q.1 ∧ q.1=q.2 then 1 else 0))) =
      (Matrix.trace A)^2+(∑ p : Fin n × Fin n, ((A p.1 p.2)^2+A p.1 p.2*A p.2 p.1))-
        2*(∑ i : Fin n, (A i i)^2) := by
  have he (p q : Fin n × Fin n) :
      A p.1 p.2*A q.1 q.2*
        ((if p.1=p.2 ∧ q.1=q.2 then 1 else 0)+(if p.1=q.1 ∧ p.2=q.2 then 1 else 0)+
          (if p.1=q.2 ∧ p.2=q.1 then 1 else 0)-2*(if p.1=p.2 ∧ p.2=q.1 ∧ q.1=q.2 then 1 else 0)) =
      A p.1 p.2*A q.1 q.2*(if p.1=p.2 ∧ q.1=q.2 then 1 else 0)+
      A p.1 p.2*A q.1 q.2*(if p.1=q.1 ∧ p.2=q.2 then 1 else 0)+
      A p.1 p.2*A q.1 q.2*(if p.1=q.2 ∧ p.2=q.1 then 1 else 0)-
      (A p.1 p.2*A q.1 q.2*(if p.1=p.2 ∧ p.2=q.1 ∧ q.1=q.2 then 1 else 0))*2 := by ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [wick_sum_diagonal,wick_sum_equal,wick_sum_swapped,wick_sum_all_equal]
  ring

end Stochastic.Hutchinson

namespace Stochastic.Hutchinson
open scoped BigOperators

/-- Exact variance energy, valid for symmetric and nonsymmetric matrices. -/
noncomputable def varianceEnergy {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ p : Fin n × Fin n, if p.1=p.2 then 0 else (A p.1 p.2+A p.2 p.1)^2/2

theorem offDiagonal_squares_swap {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ p : Fin n × Fin n, if p.1=p.2 then 0 else (A p.2 p.1)^2) =
      ∑ p : Fin n × Fin n, if p.1=p.2 then 0 else (A p.1 p.2)^2 := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [eq_comm]

theorem varianceEnergy_offDiagonal {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) :
    varianceEnergy A =
      ∑ p : Fin n × Fin n, if p.1=p.2 then 0 else (A p.1 p.2)^2+A p.1 p.2*A p.2 p.1 := by
  have he (p : Fin n × Fin n) :
      (if p.1=p.2 then 0 else (A p.1 p.2+A p.2 p.1)^2/2) =
        (if p.1=p.2 then 0 else (A p.1 p.2)^2+A p.1 p.2*A p.2 p.1)+
        ((if p.1=p.2 then 0 else (A p.2 p.1)^2)-
          (if p.1=p.2 then 0 else (A p.1 p.2)^2))/2 := by
    by_cases hp : p.1=p.2
    · simp only [ite_eq_left hp,sub_self,zero_div,add_zero]
    · simp only [ite_eq_right hp]
      ring
  unfold varianceEnergy
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,offDiagonal_squares_swap]
  ring

theorem varianceEnergy_correction {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) :
    varianceEnergy A =
      (∑ p : Fin n × Fin n, ((A p.1 p.2)^2+A p.1 p.2*A p.2 p.1))-
        2*(∑ i : Fin n, (A i i)^2) := by
  have hsplit :
      (∑ p : Fin n × Fin n, ((A p.1 p.2)^2+A p.1 p.2*A p.2 p.1)) =
        (∑ p : Fin n × Fin n, if p.1=p.2 then 2*(A p.1 p.1)^2 else 0)+
        ∑ p : Fin n × Fin n, if p.1=p.2 then 0 else (A p.1 p.2)^2+A p.1 p.2*A p.2 p.1 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.1=p.2
    · simp only [ite_eq_left hp,add_zero]
      rw [hp]
      ring
    · simp only [ite_eq_right hp,zero_add]
  rw [hsplit,varianceEnergy_offDiagonal]
  have hdiag : (∑ p : Fin n × Fin n, if p.1=p.2 then 2*(A p.1 p.1)^2 else 0) =
      2*(∑ i : Fin n, (A i i)^2) := by
    simp [Fintype.sum_prod_type,Finset.mul_sum]
  rw [hdiag]
  ring

theorem varianceEnergy_nonneg {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ varianceEnergy A := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs <;> positivity

theorem varianceEnergy_bound {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ) :
    varianceEnergy A ≤
      2*(∑ p : Fin n × Fin n, if p.1=p.2 then 0 else (A p.1 p.2)^2) := by
  have he (p : Fin n × Fin n) :
      (if p.1=p.2 then 0 else (A p.1 p.2+A p.2 p.1)^2/2) ≤
        (if p.1=p.2 then 0 else (A p.1 p.2)^2)+
        (if p.1=p.2 then 0 else (A p.2 p.1)^2) := by
    by_cases hp : p.1=p.2
    · simp only [ite_eq_left hp,add_zero,le_refl]
    · simp only [ite_eq_right hp]
      nlinarith [sq_nonneg (A p.1 p.2-A p.2 p.1)]
  have h := Finset.sum_le_sum (fun p (_ : p ∈ (Finset.univ : Finset (Fin n × Fin n))) => he p)
  rw [Finset.sum_add_distrib,offDiagonal_squares_swap] at h
  exact h.trans_eq (by ring)

theorem varianceEnergy_symmetric {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ i j, A i j=A j i) :
    varianceEnergy A =
      2*(∑ p : Fin n × Fin n, if p.1=p.2 then 0 else (A p.1 p.2)^2) := by
  unfold varianceEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.1=p.2
  · simp only [ite_eq_left hp,mul_zero]
  · simp only [ite_eq_right hp]
    rw [hsymm p.2 p.1]
    ring

end Stochastic.Hutchinson
