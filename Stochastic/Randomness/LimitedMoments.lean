-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Polynomial
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! Limited independence as a reusable analysis contract. Products involving
at most `k` distinct sites have their independent-product integrals, with
integrability proved from the marginal integrability rather than assumed for
the product. Repeated uses of a site belong in its single marginal function. -/

namespace Stochastic

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : ι → Ω → α} {k : Nat}

def LimitedIndependent (k : Nat) (X : ι → Ω → α) (P : Measure Ω) : Prop :=
  ∀ (t : Nat) (sites : Fin t → ι), Function.Injective sites → t ≤ k →
    iIndepFun (fun i => X (sites i)) P

theorem constant_iIndepFun [IsProbabilityMeasure P] (c : ι → α) :
    iIndepFun (fun i (_ : Ω) => c i) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, c i ∈ sets i
  · have hall : (⋂ i ∈ S, (fun _ : Ω => c i) ⁻¹' sets i) = Set.univ := by
      ext omega
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact h
    rw [hall, measure_univ]
    symm
    apply Finset.prod_eq_one
    intro i hi
    have hpre : (fun _ : Ω => c i) ⁻¹' sets i = Set.univ := by
      ext omega
      simp [h i hi]
    rw [hpre, measure_univ]
  · push Not at h
    obtain ⟨i, hi, hnot⟩ := h
    have hpre : (fun _ : Ω => c i) ⁻¹' sets i = ∅ := by
      ext omega
      simp [hnot]
    have hall : (⋂ j ∈ S, (fun _ : Ω => c j) ⁻¹' sets j) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro omega hmem
      exact hnot (Set.mem_iInter.mp (Set.mem_iInter.mp hmem i) hi)
    rw [hall, measure_empty, Finset.prod_eq_zero hi (by rw [hpre, measure_empty])]

namespace LimitedIndependent

theorem constant [IsProbabilityMeasure P] (c : ι → α) (k : Nat) :
    LimitedIndependent k (fun i (_ : Ω) => c i) P := by
  intro t sites _ _
  exact constant_iIndepFun (fun i => c (sites i))

theorem probability (hX : LimitedIndependent k X P) : IsProbabilityMeasure P :=
  (hX 0 Fin.elim0 (by intro i; exact Fin.elim0 i) (Nat.zero_le k)).isProbabilityMeasure

theorem mono (hX : LimitedIndependent k X P) {j : Nat} (hj : j ≤ k) :
    LimitedIndependent j X P := by
  intro t sites hinj ht
  exact hX t sites hinj (ht.trans hj)

theorem finite [DecidableEq ι] (hX : LimitedIndependent k X P) (s : Finset ι)
    (hs : s.card ≤ k) : iIndepFun (fun i : s => X i.val) P := by
  let e := Fintype.equivFin s
  have h := hX (Fintype.card s) (fun i => (e.symm i).val)
    (Subtype.val_injective.comp e.symm.injective) (by simpa using hs)
  exact iIndepFun.of_precomp e.symm.surjective h

theorem comp {β : Type*} [MeasurableSpace β] (hX : LimitedIndependent k X P)
    (f : ι → α → β) (hf : ∀ i, Measurable (f i)) :
    LimitedIndependent k (fun i => f i ∘ X i) P := by
  intro t sites hinj ht
  exact (hX t sites hinj ht).comp (fun i => f (sites i)) (fun i => hf (sites i))

theorem independent [DecidableEq ι] (hX : LimitedIndependent k X P) (hk : 2 ≤ k)
    (i j : ι) (hij : i ≠ j) : IndepFun (X i) (X j) P := by
  let s : Finset ι := {i,j}
  let a : s := ⟨i, by simp [s]⟩
  let b : s := ⟨j, by simp [s]⟩
  have hab : a ≠ b := fun h => hij (congrArg Subtype.val h)
  exact (hX.finite s (Finset.card_le_two.trans hk)).indepFun hab

theorem independent_pairs [DecidableEq ι] (hX : LimitedIndependent k X P)
    (hk : 4 ≤ k) (mX : ∀ i, AEMeasurable (X i) P) (i j r s : ι)
    (hir : i ≠ r) (his : i ≠ s) (hjr : j ≠ r) (hjs : j ≠ s) :
    IndepFun (fun omega => (X i omega, X j omega))
      (fun omega => (X r omega, X s omega)) P := by
  let U : Finset ι := {i,j,r,s}
  let a : U := ⟨i, by simp [U]⟩
  let b : U := ⟨j, by simp [U]⟩
  let c : U := ⟨r, by simp [U]⟩
  let d : U := ⟨s, by simp [U]⟩
  exact (hX.finite U (Finset.card_le_four.trans hk)).indepFun_prodMk_prodMk₀
    (fun u => mX u.val) a b c d
    (fun h => hir (congrArg Subtype.val h)) (fun h => his (congrArg Subtype.val h))
    (fun h => hjr (congrArg Subtype.val h)) (fun h => hjs (congrArg Subtype.val h))

theorem integral_finset_prod_comp [DecidableEq ι] (hX : LimitedIndependent k X P)
    (s : Finset ι) (hs : s.card ≤ k) (f : ι → α → ℝ)
    (mX : ∀ i ∈ s, AEMeasurable (X i) P) (mf : ∀ i ∈ s, Measurable (f i)) :
    (∫ omega, ∏ i ∈ s, f i (X i omega) ∂P) =
      ∏ i ∈ s, ∫ omega, f i (X i omega) ∂P := by
  have hprod (omega : Ω) : (∏ i : s, f i.val (X i.val omega)) =
      ∏ i ∈ s, f i (X i omega) :=
    Finset.prod_coe_sort s (fun i => f i (X i omega))
  have h := (hX.finite s hs).integral_fun_prod_comp
      (f := fun i : s => f i.val)
      (fun i => mX i.val i.property)
      (fun i => (mf i.val i.property).aestronglyMeasurable)
  simpa only [hprod, Finset.prod_coe_sort s (fun i =>
    ∫ omega, f i (X i omega) ∂P)] using h

theorem integrable_finset_prod_comp [DecidableEq ι] (hX : LimitedIndependent k X P)
    (s : Finset ι) (hs : s.card ≤ k) (f : ι → α → ℝ)
    (mX : ∀ i ∈ s, AEMeasurable (X i) P) (mf : ∀ i ∈ s, Measurable (f i))
    (hf : ∀ i ∈ s, Integrable (fun omega => f i (X i omega)) P) :
    Integrable (fun omega => ∏ i ∈ s, f i (X i omega)) P := by
  let := hX.probability
  let Y : Ω → (s → α) := fun omega i => X i.val omega
  have mY : AEMeasurable Y P := AEMeasurable.of_eval fun i => mX i.val i.property
  have hmap : P.map Y = Measure.pi (fun i : s => P.map (X i.val)) :=
    (hX.finite s hs).map_fun_eq_pi_map (fun i => mX i.val i.property)
  have hfmap (i : s) : Integrable (f i.val) (P.map (X i.val)) :=
    (integrable_map_measure (mf i.val i.property).aestronglyMeasurable
      (mX i.val i.property)).mpr (hf i.val i.property)
  have hp := Integrable.fintype_prod hfmap
  rw [← hmap] at hp
  have hprod : (fun omega : Ω => ∏ i : s, f i.val (X i.val omega)) =
      fun omega => ∏ i ∈ s, f i (X i omega) := by
    funext omega
    exact Finset.prod_coe_sort s (fun i => f i (X i omega))
  simpa only [Y, Function.comp_def, hprod] using hp.comp_aemeasurable mY

end LimitedIndependent

namespace PolynomialGenerator

variable {p : Nat} [Fact p.Prime]

theorem limited_independent (k : Nat) (hk : k ≤ p) :
    LimitedIndependent k (fun i : Fin p => fun seed : Fin k → Fin p => index seed i)
      (seedProgram (p := p) k).law.toMeasure := by
  intro t sites hinj ht
  exact independent_tuple sites hinj ht hk

end PolynomialGenerator

end Stochastic
