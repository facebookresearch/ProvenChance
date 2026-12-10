-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.IID
@[expose] public section

namespace Stochastic.FiniteIID
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {α : Type} {β : Type}

/-- Independent finite tuples for an arbitrary PMF, including categorical
laws not represented by a bounded finite uniform-draw program. -/
noncomputable def pmf (p : PMF α) : (n : Nat) → PMF (Fin n → α)
  | 0 => PMF.pure Fin.elim0
  | n+1 => p.bind (fun value => (pmf p n).map (Fin.cons value))

open scoped Classical in
private theorem map_cons_apply {n : Nat} (p : PMF (Fin n → α))
    (a x : α) (values : Fin n → α) :
    (p.map (Fin.cons (α := fun _ : Fin (n + 1) => α) a)) (Fin.cons x values) =
      if x = a then p values else 0 := by
  classical
  by_cases h : x = a
  · subst x
    simp [PMF.map_apply, Fin.cons_inj]
  · simp [PMF.map_apply, Fin.cons_inj, h]

/-- Each sample vector has the product of its coordinate probabilities.
The result type does not need to be finite. -/
@[simp] theorem law_pmf_apply (n : Nat) (p : PMF α) (values : Fin n → α) :
    pmf p n values = ∏ i, p (values i) := by
  classical
  induction n with
  | zero =>
      have h : (Fin.elim0 : Fin 0 → α) = values := funext (fun i => Fin.elim0 i)
      simp [pmf, h]
  | succ n ih =>
      simp only [pmf]
      calc
        _ = p (values 0) * pmf p n (Fin.tail values) := by
          conv_lhs => rw [← Fin.cons_self_tail values]
          simp only [PMF.bind_apply, map_cons_apply, mul_ite, mul_zero]
          simp
        _ = p (values 0) * ∏ i : Fin n, p (values i.succ) := by
          rw [ih]
          rfl
        _ = ∏ i : Fin (n + 1), p (values i) := by
          rw [Fin.prod_univ_succ]

/-- Rectangular events factor into the product of their single-run probabilities.
This is valid for any result type, including real-valued programs. -/
theorem law_pmf_rectangle (n : Nat) (p : PMF α) (sets : Fin n → Set α) :
    (pmf p n).toOuterMeasure (Set.univ.pi sets) =
      ∏ i, p.toOuterMeasure (sets i) := by
  classical
  induction n with
  | zero =>
      simp only [pmf, PMF.toOuterMeasure_pure_apply]
      have hmem : (Fin.elim0 : Fin 0 → α) ∈ Set.univ.pi sets :=
        Set.mem_pi.mpr (fun i _ => Fin.elim0 i)
      rw [ite_eq_left hmem]
      simp
  | succ n ih =>
      have hpre (a : α) :
          (Fin.cons (α := fun _ : Fin (n + 1) => α) a) ⁻¹' Set.univ.pi sets =
            if a ∈ sets 0 then Set.univ.pi (fun i : Fin n => sets i.succ) else ∅ := by
        by_cases ha : a ∈ sets 0 <;> ext values <;>
          simp [Set.mem_pi, Fin.forall_fin_succ, ha]
      simp only [pmf, PMF.toOuterMeasure_bind_apply,
        PMF.toOuterMeasure_map_apply]
      rw [Fin.prod_univ_succ]
      have hterm (a : α) :
          p a * (pmf p n).toOuterMeasure
              ((Fin.cons (α := fun _ : Fin (n + 1) => α) a) ⁻¹' Set.univ.pi sets) =
            (if a ∈ sets 0 then p a else 0) *
              ∏ i : Fin n, p.toOuterMeasure (sets i.succ) := by
        rw [hpre a]
        split_ifs
        · rw [ih]
        · simp
      rw [tsum_congr hterm, ENNReal.tsum_mul_right]
      simp only [PMF.toOuterMeasure_apply, Set.indicator_apply]

/-- The law of repeated executions is exactly the product of the single-run
measures. No countability assumption on the result type is needed. -/
theorem law_pmf_toMeasure [MeasurableSpace α] (n : Nat) (p : PMF α) :
    (pmf p n).toMeasure = Measure.pi (fun _ : Fin n => p.toMeasure) := by
  symm
  apply Measure.pi_eq
  intro sets hsets
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.univ_pi hsets),
    law_pmf_rectangle]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hsets i)]


end Stochastic.FiniteIID
