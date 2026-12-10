-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Cost
public import Stochastic.Randomness.TotalVariation
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators ENNReal

open scoped Classical in
noncomputable def eventMass {N : Nat} (mass : Speculative.Mass N) (event : Set (Fin N)) : ℚ :=
  ∑ a, if a ∈ event then mass.values[a.val] else 0

theorem eventMass_nonnegative {N : Nat} (mass : Speculative.Mass N) (event : Set (Fin N)) :
    0 ≤ eventMass mass event := by
  classical
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact mass.nonnegative a
  · exact le_rfl

theorem eventMass_law {N : Nat} (mass : Speculative.Mass N) (event : Set (Fin N)) :
    mass.pmf.toOuterMeasure event=ENNReal.ofReal (eventMass mass event : ℝ) := by
  classical
  exact mass.sparseLaw.event_probability (fun a => a ∈ event)

/-- The event comparison is derived directly from the coupling marginals.
Every off-diagonal pair is charged at least one unit of distance. -/
theorem Joint.event_bound {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right)
    (distance : Fin N → Fin N → ℚ) (nonnegative : ∀ a b, 0 ≤ distance a b)
    (separated : ∀ a b, a ≠ b → 1 ≤ distance a b) (event : Set (Fin N)) :
    eventMass left event ≤ eventMass right event+joint.cost distance := by
  classical
  have first : eventMass left event=∑ a : Fin N, ∑ b : Fin N, if a ∈ event then joint.weight a b else 0 := by
    unfold eventMass
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ event
    · simp only [ha,ite_true,joint.first]
    · simp only [ha,ite_false,Finset.sum_const_zero]
  have second : eventMass right event=∑ a : Fin N, ∑ b : Fin N, if b ∈ event then joint.weight a b else 0 := by
    unfold eventMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∈ event
    · simp only [hb,ite_true,joint.second]
    · simp only [hb,ite_false,Finset.sum_const_zero]
  rw [first,second,Joint.cost,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  by_cases ha : a ∈ event <;> by_cases hb : b ∈ event
  · simp only [ha,hb,ite_true]
    exact le_add_of_nonneg_right (mul_nonneg (joint.nonnegative a b) (nonnegative a b))
  · simp only [ha,hb,ite_true,ite_false,zero_add]
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (separated a b hab) (joint.nonnegative a b)
  · simp only [ha,hb,ite_true,ite_false]
    exact add_nonneg (joint.nonnegative a b) (mul_nonneg (joint.nonnegative a b) (nonnegative a b))
  · simp only [ha,hb,ite_false,zero_add]
    exact mul_nonneg (joint.nonnegative a b) (nonnegative a b)

/-- A proved rational coupling produces an all-event PMF law guarantee. -/
theorem Joint.approximation {N : Nat} {left right : Speculative.Mass N} (joint : Joint left right)
    (distance : Fin N → Fin N → ℚ) (nonnegative : ∀ a b, 0 ≤ distance a b)
    (separated : ∀ a b, a ≠ b → 1 ≤ distance a b) :
    LawApproximation left.pmf right.pmf 1 (ENNReal.ofReal (joint.cost distance : ℝ)) := by
  constructor
  intro event
  rw [one_mul,eventMass_law,eventMass_law,← ENNReal.ofReal_add
    (by exact_mod_cast eventMass_nonnegative right event)
    (by exact_mod_cast joint.cost_nonnegative distance nonnegative)]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast joint.event_bound distance nonnegative separated event

end Stochastic.FiniteCoupling
