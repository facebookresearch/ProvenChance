-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.BitNonDyadic

@[expose] public section

/-! Exact column arithmetic for a rational categorical DDG tree. Residues
keep the state bounded by the common denominator, while the active-node
count and digit columns satisfy the full branch conservation identity. -/

namespace Stochastic.CategoricalDigits

open scoped BigOperators

theorem double_div (x N : Nat) (hN : 0 < N) :
    (2*x)/N = 2*(x/N)+(2*(x%N))/N := by
  have hx : x = x%N+(x/N)*N := by
    simpa only [Nat.mul_comm] using (Nat.mod_add_div x N).symm
  have he : 2*x = 2*(x%N)+(2*(x/N))*N := by
    calc
      2*x = 2*(x%N+(x/N)*N) := congrArg (fun y => 2*y) hx
      _ = _ := by ring
  calc
    (2*x)/N = (2*(x%N)+(2*(x/N))*N)/N := congrArg (fun y => y/N) he
    _ = (2*(x%N))/N+2*(x/N) := Nat.add_mul_div_right _ _ hN
    _ = _ := Nat.add_comm _ _

theorem digit_lt_two (x N : Nat) (hN : 0 < N) : (2*(x%N))/N < 2 := by
  apply (Nat.div_lt_iff_lt_mul hN).mpr
  have h := Nat.mod_lt x hN
  omega

structure Table (M : Nat) where
  weights : Fin M → Nat
  denominator : Nat
  positive : 0 < denominator
  normalized : ∑ i, weights i = denominator
  proper : ∀ i, weights i < denominator

def Table.quotient {M : Nat} (table : Table M) (depth : Nat) (i : Fin M) : Nat :=
  (2^depth*table.weights i)/table.denominator

def Table.residue {M : Nat} (table : Table M) (depth : Nat) (i : Fin M) : Nat :=
  (2^depth*table.weights i)%table.denominator

def Table.digit {M : Nat} (table : Table M) (depth : Nat) (i : Fin M) : Nat :=
  2*table.residue depth i/table.denominator

def Table.active {M : Nat} (table : Table M) (depth : Nat) : Nat :=
  2^depth-∑ i, table.quotient depth i

def Table.leaves {M : Nat} (table : Table M) (depth : Nat) : Nat :=
  ∑ i, table.digit depth i

theorem Table.residue_lt {M : Nat} (table : Table M) (depth : Nat) (i : Fin M) :
    table.residue depth i < table.denominator := Nat.mod_lt _ table.positive

theorem Table.digit_bound {M : Nat} (table : Table M) (depth : Nat) (i : Fin M) :
    table.digit depth i < 2 := digit_lt_two _ _ table.positive

theorem Table.quotient_next {M : Nat} (table : Table M) (depth : Nat) (i : Fin M) :
    table.quotient (depth+1) i = 2*table.quotient depth i+table.digit depth i := by
  unfold Table.quotient Table.digit Table.residue
  rw [Nat.pow_succ]
  rw [show 2^depth*2*table.weights i = 2*(2^depth*table.weights i) by ring]
  exact double_div _ _ table.positive

theorem Table.decomposition {M : Nat} (table : Table M) (depth : Nat) :
    (∑ i, table.residue depth i)+table.denominator*(∑ i, table.quotient depth i) =
      table.denominator*2^depth := by
  have h : (∑ i, (table.residue depth i+table.denominator*table.quotient depth i)) =
      ∑ i, 2^depth*table.weights i := by
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.mod_add_div _ _
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,table.normalized] at h
  simpa only [Nat.mul_comm] using h

theorem Table.quotient_sum_le {M : Nat} (table : Table M) (depth : Nat) :
    (∑ i, table.quotient depth i) ≤ 2^depth := by
  have h := table.decomposition depth
  exact Nat.le_of_mul_le_mul_left (by omega) table.positive

theorem Table.residue_sum {M : Nat} (table : Table M) (depth : Nat) :
    (∑ i, table.residue depth i) = table.denominator*table.active depth := by
  have h := table.decomposition depth
  have hq := table.quotient_sum_le depth
  unfold Table.active
  rw [Nat.mul_sub_left_distrib]
  omega

theorem Table.active_initial {M : Nat} (table : Table M) : table.active 0 = 1 := by
  have hq : ∀ i, table.quotient 0 i = 0 := by
    intro i
    simpa only [Table.quotient,Nat.pow_zero,Nat.one_mul] using Nat.div_eq_of_lt (table.proper i)
  simp only [Table.active,Nat.pow_zero,hq,Finset.sum_const_zero,Nat.sub_zero]

theorem Table.branch_conservation {M : Nat} (table : Table M) (depth : Nat) :
    table.leaves depth+table.active (depth+1) = 2*table.active depth := by
  have hq := table.quotient_sum_le depth
  have hq' := table.quotient_sum_le (depth+1)
  have hs : (∑ i, table.quotient (depth+1) i) =
      2*(∑ i, table.quotient depth i)+table.leaves depth := by
    simp_rw [table.quotient_next]
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    rfl
  unfold Table.active at *
  rw [Nat.pow_succ] at hq' ⊢
  omega

end Stochastic.CategoricalDigits
