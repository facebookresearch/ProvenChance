-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.FairBitSuffix

@[expose] public section
namespace Stochastic.CountablePartition
open MeasureTheory ProbabilityTheory
variable {Ω β γ : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
  [Countable β] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : Ω → β) (Y : Ω → γ) (ν : Measure γ)

def fiber (b : β) : Set Ω := {ω | X ω=b}

omit [MeasurableSpace Ω] [MeasurableSpace β] [Countable β] in
theorem fiber_union (A : Set β) : X ⁻¹' A = ⋃ b ∈ A, fiber X b := by
  ext ω
  simp only [Set.mem_preimage,Set.mem_iUnion,fiber,Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨X ω,h,rfl⟩
  · rintro ⟨b,hb,h⟩
    exact h.symm ▸ hb

omit [MeasurableSpace Ω] [MeasurableSpace β] [Countable β] in
theorem fiber_disjoint (A : Set β) : A.PairwiseDisjoint (fiber X) := by
  intro b _ c _ hbc
  apply Set.disjoint_left.mpr
  intro ω hb hc
  exact hbc (hb.symm.trans hc)

omit [Countable β] in
theorem fiber_measurable (hX : Measurable X) (b : β) (hb : MeasurableSet {b}) :
    MeasurableSet (fiber X b) := hb.preimage hX

variable [MeasurableSingletonClass β]

omit [IsProbabilityMeasure μ] in
/-- Countable atomic factorization determines every measurable output event. -/
theorem factor_sets (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ b B, MeasurableSet B → μ (fiber X b ∩ Y ⁻¹' B)=μ (fiber X b)*ν B)
    (A : Set β) (B : Set γ) (hB : MeasurableSet B) :
    μ (X ⁻¹' A ∩ Y ⁻¹' B)=μ (X ⁻¹' A)*ν B := by
  have hm : ∀ b, MeasurableSet (fiber X b) := fun b => (measurableSet_singleton b).preimage hX
  have hi : (X ⁻¹' A ∩ Y ⁻¹' B) = ⋃ b ∈ A, fiber X b ∩ Y ⁻¹' B := by
    rw [fiber_union]
    ext ω
    simp only [Set.mem_inter_iff,Set.mem_iUnion]
    constructor
    · rintro ⟨⟨b,hb,hf⟩,hY⟩
      exact ⟨b,hb,hf,hY⟩
    · rintro ⟨b,hb,hf,hY⟩
      exact ⟨⟨b,hb,hf⟩,hY⟩
  have hd : A.PairwiseDisjoint (fun b => fiber X b ∩ Y ⁻¹' B) := by
    intro b hb c hc hbc
    exact (fiber_disjoint X A hb hc hbc).mono Set.inter_subset_left Set.inter_subset_left
  rw [hi,measure_biUnion (Set.to_countable A) hd
    (fun b _ => (hm b).inter (hB.preimage hY))]
  simp_rw [h _ B hB]
  rw [ENNReal.tsum_mul_right,← measure_biUnion (Set.to_countable A) (fiber_disjoint X A) (fun b _ => hm b),
    ← fiber_union]

/-- A probability partition proves the suffix law and independence together. -/
theorem law_and_independence (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ b B, MeasurableSet B → μ (fiber X b ∩ Y ⁻¹' B)=μ (fiber X b)*ν B) :
    μ.map Y=ν ∧ IndepFun X Y μ := by
  have hYlaw : ∀ B, MeasurableSet B → μ (Y ⁻¹' B)=ν B := by
    intro B hB
    have hf := factor_sets μ X Y ν hX hY h Set.univ B hB
    simpa only [Set.preimage_univ,Set.univ_inter,measure_univ,one_mul] using hf
  constructor
  · apply Measure.ext
    intro B hB
    rw [Measure.map_apply hY hB]
    exact hYlaw B hB
  · apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro A B _ hB
    rw [hYlaw B hB]
    exact factor_sets μ X Y ν hX hY h A B hB

end Stochastic.CountablePartition
