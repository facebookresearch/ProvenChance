-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CountablePartition
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
@[expose] public section

/-! Measurable regeneration yields complete IID finite output laws and additive expected costs. -/

namespace Stochastic.Regeneration
section EventLaws
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → β) (R : Ω → Ω)

omit [IsProbabilityMeasure μ] in
theorem iterate_law (hR : Measurable R) (law : μ.map R=μ) (n : Nat) : μ.map R^[n]=μ := by
  exact (show MeasurePreserving R μ μ from ⟨hR,law⟩).iterate n |>.map_eq

def observations (n : Nat) (ω : Ω) : Fin n → β := fun i => X (R^[i.val] ω)

theorem measurable_observations (hX : Measurable X) (hR : Measurable R) (n : Nat) : Measurable (observations X R n) :=
  measurable_pi_iff.mpr (fun i => hX.comp (hR.iterate i.val))

omit [IsProbabilityMeasure μ] in
theorem coordinate_law (hX : Measurable X) (hR : Measurable R) (law : μ.map R=μ) (n : Nat) : μ.map (fun ω => X (R^[n] ω))=μ.map X := by
  change μ.map (X ∘ R^[n])=μ.map X
  rw [← Measure.map_map hX (hR.iterate n),iterate_law μ R hR law n]

/-- The complete finite output sequence factors on arbitrary measurable
coordinate events, not only on individual output values. -/
theorem joint_event (hX : Measurable X) (hR : Measurable R) (law : μ.map R=μ)
    (independent : IndepFun X R μ) (n : Nat) (B : Fin n → Set β) (hB : ∀ i, MeasurableSet (B i)) :
    μ {ω | ∀ i, observations X R n ω i ∈ B i} = ∏ i, μ (X ⁻¹' B i) := by
  induction n with
  | zero => simp only [Fin.forall_fin_zero,Set.ofPred_true,measure_univ,Fin.prod_univ_zero]
  | succ n ih =>
      let C : Set Ω := {ω | ∀ i : Fin n, observations X R n ω i ∈ B i.succ}
      have hC : MeasurableSet C := by
        have heC : C = ⋂ i : Fin n, (fun ω => observations X R n ω i) ⁻¹' B i.succ := by
          ext ω
          simp only [C,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_preimage]
        rw [heC]
        exact MeasurableSet.iInter (fun i =>
          (hB i.succ).preimage (hX.comp (hR.iterate i.val)))
      have he : {ω | ∀ i, observations X R (n+1) ω i ∈ B i} = X ⁻¹' B 0 ∩ R ⁻¹' C := by
        ext ω
        simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,
          Fin.forall_fin_succ,observations,Fin.val_zero,Function.iterate_zero_apply,
          Fin.val_succ,Function.iterate_succ_apply,C]
      rw [he,independent.measure_inter_preimage_eq_mul (B 0) C (hB 0) hC]
      have hc : μ (R ⁻¹' C)=μ C := by
        rw [← Measure.map_apply hR hC,law]
      rw [hc]
      exact congrArg (μ (X ⁻¹' B 0) * ·) (ih (fun i => B i.succ) (fun i => hB i.succ)) |>.trans
        (Fin.prod_univ_succ (fun i => μ (X ⁻¹' B i))).symm

end EventLaws
section IID

open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → β) (R : Ω → Ω)

theorem finite_iid (hX : Measurable X) (hR : Measurable R) (law : μ.map R=μ)
    (independent : IndepFun X R μ) (n : Nat) :
    iIndepFun (fun i : Fin n => fun ω => observations X R n ω i) μ := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S B hB
  let C (i : Fin n) : Set β := if i ∈ S then B i else Set.univ
  have hC : ∀ i, MeasurableSet (C i) := by
    intro i
    dsimp only [C]
    split_ifs with hi
    · exact hB i hi
    · exact MeasurableSet.univ
  have hj := joint_event μ X R hX hR law independent n C hC
  have he : {ω | ∀ i, observations X R n ω i ∈ C i} =
      ⋂ i ∈ S, (fun ω => observations X R n ω i) ⁻¹' B i := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_preimage]
    constructor
    · intro h i hi
      simpa only [C,ite_eq_left hi] using h i
    · intro h i
      by_cases hi : i ∈ S
      · simpa only [C,ite_eq_left hi] using h i hi
      · simp only [C,ite_eq_right hi,Set.mem_univ]
  rw [he] at hj
  refine hj.trans ?_
  calc
    _ = ∏ i ∈ S, μ (X ⁻¹' C i) :=
      (Finset.prod_subset (Finset.subset_univ S) (fun i _ hi => by
        simp only [C,ite_eq_right hi,Set.preimage_univ,measure_univ])).symm
    _ = ∏ i ∈ S, μ ((fun ω => observations X R n ω i) ⁻¹' B i) := by
      apply Finset.prod_congr rfl
      intro i hi
      dsimp only [C]
      rw [ite_eq_left hi]
      change μ (X ⁻¹' B i)=μ ((fun ω => X (R^[i.val] ω)) ⁻¹' B i)
      have hm := coordinate_law μ X R hX hR law i.val
      have hbi := hB i hi
      exact (Measure.map_apply hX hbi).symm.trans
        ((congrArg (fun ν : Measure β => ν (B i)) hm.symm).trans
          (Measure.map_apply (hX.comp (hR.iterate i.val)) hbi))

theorem finite_joint_law (hX : Measurable X) (hR : Measurable R) (law : μ.map R=μ)
    (independent : IndepFun X R μ) (n : Nat) :
    μ.map (observations X R n)=Measure.pi (fun _ : Fin n => μ.map X) := by
  have h := iIndepFun.map_fun_eq_pi_map
    (fun i : Fin n => (hX.comp (hR.iterate i.val)).aemeasurable)
    (finite_iid μ X R hX hR law independent n)
  exact h.trans (congrArg Measure.pi (funext (fun i : Fin n =>
    coordinate_law μ X R hX hR law i.val)))

end IID
section Cost

open MeasureTheory
open scoped BigOperators ENNReal
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (R : Ω → Ω)

noncomputable def totalCost (cost : Ω → ENNReal) (n : Nat) (ω : Ω) : ENNReal :=
  ∑ i : Fin n, cost (R^[i.val] ω)

theorem totalCost_expectation (hR : Measurable R) (law : μ.map R=μ)
    (cost : Ω → ENNReal) (hc : Measurable cost) (n : Nat) :
    (∫⁻ ω, totalCost R cost n ω ∂μ)=(n : ENNReal)*(∫⁻ ω, cost ω ∂μ) := by
  unfold totalCost
  rw [lintegral_finsetSum (f := fun (i : Fin n) (ω : Ω) => cost (R^[i.val] ω))
    Finset.univ (fun i _ => hc.comp (hR.iterate i.val))]
  have he (i : Fin n) : (∫⁻ ω, cost (R^[i.val] ω) ∂μ)=∫⁻ ω, cost ω ∂μ := by
    rw [← lintegral_map hc (hR.iterate i.val),iterate_law μ R hR law i.val]
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Cost
end Stochastic.Regeneration
