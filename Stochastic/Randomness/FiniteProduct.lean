-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.FiniteIIDPMF
@[expose] public section

namespace Stochastic.FiniteProduct
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
variable {α β : Type*}

/-- A finite independent product permits a different PMF at every coordinate. -/
noncomputable def pmf : {n : Nat} → (Fin n → PMF α) → PMF (Fin n → α)
  | 0,_ => PMF.pure Fin.elim0
  | n+1,p => (p 0).bind (fun value => (pmf (fun i : Fin n => p i.succ)).map (Fin.cons value))

open scoped Classical in
private theorem map_cons_apply {n : Nat} (p : PMF (Fin n → α))
    (a x : α) (values : Fin n → α) :
    (p.map (Fin.cons (α := fun _ : Fin (n+1) => α) a)) (Fin.cons x values)=
      if x=a then p values else 0 := by
  by_cases h : x=a
  · subst x
    simp [PMF.map_apply,Fin.cons_inj]
  · simp [PMF.map_apply,Fin.cons_inj,h]

@[simp] theorem apply_mass (n : Nat) : ∀ (p : Fin n → PMF α) (values : Fin n → α),
    pmf p values=∏ i,p i (values i) := by
  classical
  induction n with
  | zero =>
      intro p values
      have h : (Fin.elim0 : Fin 0 → α)=values := funext (fun i => Fin.elim0 i)
      simp [pmf,h]
  | succ n ih =>
      intro p values
      simp only [pmf]
      calc
        _ = p 0 (values 0)*pmf (fun i : Fin n => p i.succ) (Fin.tail values) := by
          conv_lhs => rw [← Fin.cons_self_tail values]
          simp only [PMF.bind_apply,map_cons_apply,mul_ite,mul_zero]
          simp
        _ = p 0 (values 0)*∏ i : Fin n,p i.succ (values i.succ) := by
          rw [ih]
          rfl
        _ = ∏ i : Fin (n+1),p i (values i) := by rw [Fin.prod_univ_succ]

theorem rectangle (n : Nat) : ∀ (p : Fin n → PMF α) (sets : Fin n → Set α),
    (pmf p).toOuterMeasure (univ.pi sets)=∏ i,(p i).toOuterMeasure (sets i) := by
  classical
  induction n with
  | zero =>
      intro p sets
      simp only [pmf,PMF.toOuterMeasure_pure_apply]
      have member : (Fin.elim0 : Fin 0 → α)∈univ.pi sets :=
        Set.mem_pi.mpr (fun i _ => Fin.elim0 i)
      rw [ite_eq_left member]
      simp
  | succ n ih =>
      intro p sets
      have preimage (a : α) :
          (Fin.cons (α := fun _ : Fin (n+1) => α) a) ⁻¹' univ.pi sets=
            if a∈sets 0 then univ.pi (fun i : Fin n => sets i.succ) else ∅ := by
        by_cases member : a∈sets 0 <;> ext values <;>
          simp [Set.mem_pi,Fin.forall_fin_succ,member]
      simp only [pmf,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_map_apply]
      rw [Fin.prod_univ_succ]
      have term (a : α) :
          p 0 a*(pmf (fun i : Fin n => p i.succ)).toOuterMeasure
              ((Fin.cons (α := fun _ : Fin (n+1) => α) a) ⁻¹' univ.pi sets)=
            (if a∈sets 0 then p 0 a else 0)*∏ i : Fin n,(p i.succ).toOuterMeasure (sets i.succ) := by
        rw [preimage a]
        split_ifs
        · rw [ih]
        · simp
      rw [tsum_congr term,ENNReal.tsum_mul_right]
      simp only [PMF.toOuterMeasure_apply,Set.indicator_apply]

/-- The complete nonidentical product law is derived, not assumed. -/
theorem toMeasure [MeasurableSpace α] {n : Nat} (p : Fin n → PMF α) :
    (pmf p).toMeasure=Measure.pi (fun i => (p i).toMeasure) := by
  symm
  apply Measure.pi_eq
  intro sets measurable
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.univ_pi measurable),rectangle]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurable i)]

/-- Coordinate-specific observations preserve the whole product, not merely
its marginals. -/
theorem map_coordinates [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {n : Nat} (p : Fin n → PMF α) (f : Fin n → α → β) (measurable : ∀ i,Measurable (f i)) :
    (pmf p).map (fun values i => f i (values i))=pmf (fun i => (p i).map (f i)) := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (by fun_prop),toMeasure,toMeasure,
    Measure.pi_map_pi (μ := fun i => (p i).toMeasure) (f := f) (fun i => (measurable i).aemeasurable)]
  congr 1
  funext i
  exact PMF.toMeasure_map (f i) (p i) (measurable i)

end Stochastic.FiniteProduct
