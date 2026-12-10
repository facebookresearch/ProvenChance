-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Joint
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators

def Joint.cost {A B : Nat} {p : Speculative.Mass A} {q : Speculative.Mass B}
    (joint : Joint p q) (distance : Fin A → Fin B → ℚ) : ℚ :=
  ∑ a, ∑ b, joint.weight a b*distance a b

theorem Joint.cost_nonnegative {A B : Nat} {p : Speculative.Mass A} {q : Speculative.Mass B}
    (joint : Joint p q) (distance : Fin A → Fin B → ℚ) (nonnegative : ∀ a b, 0 ≤ distance a b) :
    0 ≤ joint.cost distance :=
  Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => mul_nonneg (joint.nonnegative a b) (nonnegative a b)))

/-- Gluing preserves the triangle inequality for expected distance. Pairwise
couplings may differ at each edge; no global shared-map coupling is assumed. -/
theorem glue_cost_triangle {A B C : Nat} {p : Speculative.Mass A} {q : Speculative.Mass B} {r : Speculative.Mass C}
    (first : Joint p q) (second : Joint q r)
    (dAB : Fin A → Fin B → ℚ) (dBC : Fin B → Fin C → ℚ) (dAC : Fin A → Fin C → ℚ)
    (triangle : ∀ a b c, dAC a c ≤ dAB a b+dBC b c) :
    (glue first second).cost dAC ≤ first.cost dAB+second.cost dBC := by
  calc
    _ = ∑ a, ∑ b, ∑ c, triple first second a b c*dAC a c := by
      unfold Joint.cost glue
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ ≤ ∑ a, ∑ b, ∑ c, triple first second a b c*(dAB a b+dBC b c) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left (triangle a b c) (triple_nonnegative first second a b c)
    _ = first.cost dAB+second.cost dBC := by
      simp only [mul_add,Finset.sum_add_distrib]
      congr 1
      · simp_rw [← Finset.sum_mul,triple_first]
        rfl
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul,triple_second]

end Stochastic.FiniteCoupling
