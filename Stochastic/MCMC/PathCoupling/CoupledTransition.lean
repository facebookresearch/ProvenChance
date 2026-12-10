-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Transition
public import Stochastic.MCMC.PathCoupling.Cost
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators

/-- Compose an initial coupling with separately certified couplings of each
pair of transition rows. This is the actual finite coupled kernel. -/
def advance {N : Nat} {left right : Speculative.Mass N} (initial : Joint left right)
    (rows : Fin N → Speculative.Mass N)
    (transitions : ∀ a b, Joint (rows a) (rows b)) : Joint (push left rows) (push right rows) where
  weight := fun x y => ∑ pair : Fin N × Fin N, initial.weight pair.1 pair.2*(transitions pair.1 pair.2).weight x y
  nonnegative := fun x y => Finset.sum_nonneg (fun pair _ =>
    mul_nonneg (initial.nonnegative pair.1 pair.2) ((transitions pair.1 pair.2).nonnegative x y))
  first := by
    intro x
    change (∑ y : Fin N, ∑ pair : Fin N × Fin N,
      initial.weight pair.1 pair.2*(transitions pair.1 pair.2).weight x y)=(push left rows).values[x.val]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,Joint.first]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul,initial.first]
    exact (push_value left rows x).symm
  second := by
    intro y
    change (∑ x : Fin N, ∑ pair : Fin N × Fin N,
      initial.weight pair.1 pair.2*(transitions pair.1 pair.2).weight x y)=(push right rows).values[y.val]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,Joint.second]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [← Finset.sum_mul,initial.second]
    exact (push_value right rows y).symm

theorem advance_cost {N : Nat} {left right : Speculative.Mass N} (initial : Joint left right)
    (rows : Fin N → Speculative.Mass N) (transitions : ∀ a b, Joint (rows a) (rows b))
    (distance : Fin N → Fin N → ℚ) :
    (advance initial rows transitions).cost distance=
      ∑ pair : Fin N × Fin N, initial.weight pair.1 pair.2*(transitions pair.1 pair.2).cost distance := by
  change (∑ x : Fin N, ∑ y : Fin N,
    (∑ pair : Fin N × Fin N, initial.weight pair.1 pair.2*(transitions pair.1 pair.2).weight x y)*distance x y)=_
  simp only [Finset.sum_mul]
  calc
    _ = ∑ x : Fin N, ∑ pair : Fin N × Fin N, ∑ y : Fin N,
        initial.weight pair.1 pair.2*(transitions pair.1 pair.2).weight x y*distance x y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ pair : Fin N × Fin N, ∑ x : Fin N, ∑ y : Fin N,
        initial.weight pair.1 pair.2*(transitions pair.1 pair.2).weight x y*distance x y := Finset.sum_comm
    _ = _ := by simp only [Joint.cost,mul_assoc,Finset.mul_sum]

/-- A global one-step contraction propagates through the coupled kernel. -/
theorem advance_contract {N : Nat} {left right : Speculative.Mass N} (initial : Joint left right)
    (rows : Fin N → Speculative.Mass N) (transitions : ∀ a b, Joint (rows a) (rows b))
    (distance : Fin N → Fin N → ℚ) (rate : ℚ)
    (contract : ∀ a b, (transitions a b).cost distance ≤ rate*distance a b) :
    (advance initial rows transitions).cost distance ≤ rate*initial.cost distance := by
  rw [advance_cost]
  calc
    _ ≤ ∑ pair : Fin N × Fin N, initial.weight pair.1 pair.2*(rate*distance pair.1 pair.2) :=
      Finset.sum_le_sum (fun pair _ => mul_le_mul_of_nonneg_left (contract pair.1 pair.2) (initial.nonnegative pair.1 pair.2))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold Joint.cost
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring

end Stochastic.FiniteCoupling
