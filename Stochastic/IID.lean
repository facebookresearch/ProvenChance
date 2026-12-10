-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Law
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-!
# Independent executions and product measures

The product measure is derived from the program interpreter. These results
allow existing mathlib theorems about independent random variables to be
applied to actual programs.
-/

namespace Stochastic.Program

universe u v

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {α : Type u} {β : Type v}

/-- Deterministic coordinate transformations commute with the whole IID
program, including its sampling order. -/
theorem iid_map (n : Nat) (p : Program α) (f : α → β) :
    (iid n p).map (fun values i => f (values i)) = iid n (p.map f) := by
  induction n with
  | zero =>
    simp only [iid, map_pure]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [iid, map_bind, bind_map]
    rw [← ih]
    simp only [map_comp]
    congr 1
    funext a
    congr 1
    funext values i
    refine Fin.cases rfl (fun _ => rfl) i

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
@[simp] theorem law_iid_apply (n : Nat) (p : Program α) (values : Fin n → α) :
    (iid n p).law values = ∏ i, p.law (values i) := by
  classical
  induction n with
  | zero =>
      have h : (Fin.elim0 : Fin 0 → α) = values := funext (fun i => Fin.elim0 i)
      simp [iid, h]
  | succ n ih =>
      simp only [iid, law_bind, law_map]
      calc
        _ = p.law (values 0) * (iid n p).law (Fin.tail values) := by
          conv_lhs => rw [← Fin.cons_self_tail values]
          simp only [PMF.bind_apply, map_cons_apply, mul_ite, mul_zero]
          simp
        _ = p.law (values 0) * ∏ i : Fin n, p.law (values i.succ) := by
          rw [ih]
          rfl
        _ = ∏ i : Fin (n + 1), p.law (values i) := by
          rw [Fin.prod_univ_succ]

/-- Rectangular events factor into the product of their single-run probabilities.
This is valid for any result type, including real-valued programs. -/
theorem law_iid_rectangle (n : Nat) (p : Program α) (sets : Fin n → Set α) :
    (iid n p).law.toOuterMeasure (Set.univ.pi sets) =
      ∏ i, p.law.toOuterMeasure (sets i) := by
  classical
  induction n with
  | zero =>
      simp only [iid, law_pure, PMF.toOuterMeasure_pure_apply]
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
      simp only [iid, law_bind, law_map, PMF.toOuterMeasure_bind_apply,
        PMF.toOuterMeasure_map_apply]
      rw [Fin.prod_univ_succ]
      have hterm (a : α) :
          p.law a * (iid n p).law.toOuterMeasure
              ((Fin.cons (α := fun _ : Fin (n + 1) => α) a) ⁻¹' Set.univ.pi sets) =
            (if a ∈ sets 0 then p.law a else 0) *
              ∏ i : Fin n, p.law.toOuterMeasure (sets i.succ) := by
        rw [hpre a]
        split_ifs
        · rw [ih]
        · simp
      rw [tsum_congr hterm, ENNReal.tsum_mul_right]
      simp only [PMF.toOuterMeasure_apply, Set.indicator_apply]

/-- The law of repeated executions is exactly the product of the single-run
measures. No countability assumption on the result type is needed. -/
theorem law_iid_toMeasure [MeasurableSpace α] (n : Nat) (p : Program α) :
    (iid n p).law.toMeasure = Measure.pi (fun _ : Fin n => p.law.toMeasure) := by
  symm
  apply Measure.pi_eq
  intro sets hsets
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.univ_pi hsets),
    law_iid_rectangle]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hsets i)]

/-- Independence in mathlib's measure-theoretic sense, extracted from the
sampling program rather than assumed as a separate hypothesis. -/
theorem independent_iid [MeasurableSpace α] (n : Nat) (p : Program α) :
    iIndepFun (fun (i : Fin n) (values : Fin n → α) => values i) (iid n p).law.toMeasure := by
  rw [law_iid_toMeasure]
  exact iIndepFun_pi (fun _ => measurable_id.aemeasurable)

/-- Applying a measurable observation to each sample preserves independence. -/
theorem independent_iid_map [MeasurableSpace α] [MeasurableSpace β] (n : Nat) (p : Program α)
    (f : α → β) (hf : Measurable f) :
    iIndepFun (fun (i : Fin n) (values : Fin n → α) => f (values i))
      (iid n p).law.toMeasure :=
  (independent_iid n p).comp (fun _ => f) (fun _ => hf)

/-- Rectangular event probabilities of separate programs factor exactly. -/
theorem law_pair_rectangle (p : Program α) (q : Program β) (s : Set α) (t : Set β) :
    (p.pair q).law.toOuterMeasure (s ×ˢ t) = p.law.toOuterMeasure s * q.law.toOuterMeasure t := by
  classical
  have hpre (a : α) : (fun b : β => (a, b)) ⁻¹' (s ×ˢ t) = if a ∈ s then t else ∅ := by
    by_cases ha : a ∈ s <;> ext b <;> simp [ha]
  simp only [pair, joint, law_bind, law_map, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_map_apply]
  have hterm (a : α) : p.law a * q.law.toOuterMeasure ((fun b => (a, b)) ⁻¹' (s ×ˢ t)) =
      (if a ∈ s then p.law a else 0) * q.law.toOuterMeasure t := by
    rw [hpre a]
    split_ifs
    · rfl
    · simp
  rw [tsum_congr hterm, ENNReal.tsum_mul_right]
  simp only [PMF.toOuterMeasure_apply, Set.indicator_apply]

/-- The joint law of two separate programs is the product measure. -/
theorem law_pair_toMeasure [MeasurableSpace α] [MeasurableSpace β]
    (p : Program α) (q : Program β) :
    (p.pair q).law.toMeasure = p.law.toMeasure.prod q.law.toMeasure := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hs.prod ht), law_pair_rectangle,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ ht]

/-- The first and second results of separate programs are independent. -/
theorem independent_pair [MeasurableSpace α] [MeasurableSpace β]
    (p : Program α) (q : Program β) :
    IndepFun Prod.fst Prod.snd (p.pair q).law.toMeasure := by
  rw [law_pair_toMeasure]
  exact indepFun_prod measurable_id measurable_id

/-- Whole IID laws depend only on the law of the sampled program. -/
theorem law_iid_congr (n : Nat) (p q : Program α) (h : p.law = q.law) :
    (iid n p).law = (iid n q).law := by
  ext values
  simp only [law_iid_apply, h]

theorem iid_coordinate_law [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : Nat) (p : Program α) (i : Fin n) :
    (iid n p).law.map (fun values => values i) = p.law := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ (measurable_pi_apply i), law_iid_toMeasure]
  exact (measurePreserving_eval (fun _ : Fin n => p.law.toMeasure) i).map_eq

end Stochastic.Program
