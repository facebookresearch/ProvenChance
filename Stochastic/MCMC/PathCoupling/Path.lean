-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Cost
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators

/-- Coupling an identical distribution with itself retains the exact state. -/
def diagonal {N : Nat} (mass : Speculative.Mass N) : Joint mass mass where
  weight := fun a b => if a = b then mass.values[a.val] else 0
  nonnegative := by
    intro a b
    split_ifs
    · exact mass.nonnegative a
    · exact le_rfl
  first := by
    intro a
    change (∑ b : Fin N, if a = b then mass.values[a.val] else 0) = mass.values[a.val]
    calc
      _ = (if a = a then mass.values[a.val] else 0) := by
        apply Finset.sum_eq_single a
        · intro b _ hba
          exact ite_eq_right (Ne.symm hba)
        · intro ha
          exact False.elim (ha (Finset.mem_univ a))
      _ = mass.values[a.val] := ite_eq_left rfl
  second := by
    intro b
    change (∑ a : Fin N, if a = b then mass.values[a.val] else 0) = mass.values[b.val]
    calc
      _ = (if b = b then mass.values[b.val] else 0) := by
        apply Finset.sum_eq_single b
        · intro a _ hab
          exact ite_eq_right hab
        · intro hb
          exact False.elim (hb (Finset.mem_univ b))
      _ = mass.values[b.val] := ite_eq_left rfl

theorem diagonal_cost {N : Nat} (mass : Speculative.Mass N)
    (distance : Fin N → Fin N → ℚ) (self : ∀ a, distance a a = 0) :
    (diagonal mass).cost distance = 0 := by
  change (∑ a : Fin N, ∑ b : Fin N, (if a = b then mass.values[a.val] else 0)*distance a b) = 0
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  split_ifs with h
  · subst b
    rw [self,mul_zero]
  · exact zero_mul _

/-- A path carries proofs of its endpoints and each permitted graph edge. -/
inductive Path {N : Nat} (edge : Fin N → Fin N → Prop) : Fin N → Fin N → Type where
  | nil (a : Fin N) : Path edge a a
  | cons {a b c : Fin N} (permitted : edge a b) (rest : Path edge b c) : Path edge a c

def Path.length {N : Nat} {edge : Fin N → Fin N → Prop}
    (distance : Fin N → Fin N → ℚ) {a b : Fin N} : Path edge a b → ℚ
  | .nil _ => 0
  | @Path.cons _ _ a b _ _ rest => distance a b + rest.length distance

/-- The hypotheses are edgeCouplings, independently supplied couplings for each edge.
The target distributions are the actual rows of the transition kernel. -/
structure LocalCouplings {N : Nat} (rows : Fin N → Speculative.Mass N)
    (edge : Fin N → Fin N → Prop) (distance : Fin N → Fin N → ℚ) (rate : ℚ) where
  joint : ∀ a b, edge a b → Joint (rows a) (rows b)
  contract : ∀ a b (permitted : edge a b), (joint a b permitted).cost distance ≤ rate*distance a b

def Path.coupling {N : Nat} {rows : Fin N → Speculative.Mass N}
    {edge : Fin N → Fin N → Prop} {distance : Fin N → Fin N → ℚ} {rate : ℚ}
    (edgeCouplings : LocalCouplings rows edge distance rate) {a b : Fin N} :
    Path edge a b → Joint (rows a) (rows b)
  | .nil a => diagonal (rows a)
  | @Path.cons _ _ a b _ permitted rest => glue (edgeCouplings.joint a b permitted) (rest.coupling edgeCouplings)

/-- The gluing lemma extends edge contraction along every finite path. -/
theorem Path.cost_le {N : Nat} {rows : Fin N → Speculative.Mass N}
    {edge : Fin N → Fin N → Prop} {distance : Fin N → Fin N → ℚ} {rate : ℚ}
    (edgeCouplings : LocalCouplings rows edge distance rate)
    (self : ∀ a, distance a a = 0)
    (triangle : ∀ a b c, distance a c ≤ distance a b+distance b c)
    {a b : Fin N} (path : Path edge a b) :
    (path.coupling edgeCouplings).cost distance ≤ rate*path.length distance := by
  induction path with
  | nil a =>
    rw [Path.coupling,diagonal_cost _ _ self,Path.length,mul_zero]
  | @cons a b c permitted rest ih =>
    calc
      _ ≤ (edgeCouplings.joint a b permitted).cost distance+(rest.coupling edgeCouplings).cost distance :=
        glue_cost_triangle _ _ _ _ _ triangle
      _ ≤ rate*distance a b+rate*rest.length distance := add_le_add (edgeCouplings.contract a b permitted) ih
      _ = rate*(distance a b+rest.length distance) := (mul_add _ _ _).symm

/-- A certified shortest path turns the edgeCouplings estimate into global contraction.
No coupling of all starting states by one random map is required. -/
theorem global_path_contraction {N : Nat} {rows : Fin N → Speculative.Mass N}
    {edge : Fin N → Fin N → Prop} {distance : Fin N → Fin N → ℚ} {rate : ℚ}
    (edgeCouplings : LocalCouplings rows edge distance rate)
    (self : ∀ a, distance a a = 0)
    (triangle : ∀ a b c, distance a c ≤ distance a b+distance b c)
    (paths : ∀ a b, Path edge a b) (shortest : ∀ a b, (paths a b).length distance = distance a b)
    (a b : Fin N) : ((paths a b).coupling edgeCouplings).cost distance ≤ rate*distance a b := by
  simpa only [shortest] using (paths a b).cost_le edgeCouplings self triangle

end Stochastic.FiniteCoupling
