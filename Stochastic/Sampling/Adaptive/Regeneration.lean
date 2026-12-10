-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CountablePartition
@[expose] public section
namespace Stochastic.AdaptiveRegeneration
open MeasureTheory ProbabilityTheory
variable {Ω S β : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace β]
    [Countable S] [MeasurableSingletonClass S]

/-- Countable state-dependent selection is measurable for arbitrary
measurable branch functions, without enumerating the source space. -/
theorem measurable_select (state : Ω → S) (family : S → Ω → β)
    (stateMeasurable : Measurable state) (branchMeasurable : ∀ s, Measurable (family s)) :
    Measurable (fun ω => family (state ω) ω) := by
  intro B hB
  have he : (fun ω => family (state ω) ω) ⁻¹' B=
      ⋃ s : S, state ⁻¹' {s} ∩ (family s ⁻¹' B) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨state ω,rfl,h⟩
    · rintro ⟨s,hs,h⟩
      exact hs ▸ h
  rw [he]
  exact MeasurableSet.iUnion (fun s =>
    ((measurableSet_singleton s).preimage stateMeasurable).inter (hB.preimage (branchMeasurable s)))

def result (state : Ω → S) (source : Ω → Ω) (output : S → Ω → β) (ω : Ω) : S × β :=
  (state ω,output (state ω) (source ω))

def remaining (state : Ω → S) (source : Ω → Ω) (suffix : S → Ω → Ω) (ω : Ω) : Ω :=
  suffix (state ω) (source ω)

variable [Countable β] [MeasurableSingletonClass β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (state : Ω → S) (source : Ω → Ω)
    (output : S → Ω → β) (suffix : S → Ω → Ω)

/-- An adaptively selected regenerative draw has the declared conditional
branch law and leaves a fresh suffix independent of its entire retained
state/result. Independence of a stopping time is never assumed. -/
theorem law_and_independence (stateMeasurable : Measurable state) (sourceMeasurable : Measurable source)
    (sourceLaw : μ.map source=μ) (stateIndependent : IndepFun state source μ)
    (outputMeasurable : ∀ s, Measurable (output s)) (suffixMeasurable : ∀ s, Measurable (suffix s))
    (suffixLaw : ∀ s, μ.map (suffix s)=μ) (branchIndependent : ∀ s, IndepFun (output s) (suffix s) μ) :
    μ.map (remaining state source suffix)=μ ∧ IndepFun (result state source output) (remaining state source suffix) μ := by
  have resultMeasurable : Measurable (result state source output) :=
    stateMeasurable.prodMk (measurable_select state (fun s => output s ∘ source) stateMeasurable
      (fun s => (outputMeasurable s).comp sourceMeasurable))
  have remainingMeasurable : Measurable (remaining state source suffix) :=
    measurable_select state (fun s => suffix s ∘ source) stateMeasurable
      (fun s => (suffixMeasurable s).comp sourceMeasurable)
  apply CountablePartition.law_and_independence μ (result state source output) (remaining state source suffix) μ
    resultMeasurable remainingMeasurable
  rintro ⟨s,value⟩ B hB
  let atom : Set Ω := {ω | output s ω=value}
  let event : Set Ω := atom ∩ suffix s ⁻¹' B
  have atomMeasurable : MeasurableSet atom := (measurableSet_singleton value).preimage (outputMeasurable s)
  have eventMeasurable : MeasurableSet event := atomMeasurable.inter (hB.preimage (suffixMeasurable s))
  have fiber : CountablePartition.fiber (result state source output) (s,value)=state ⁻¹' {s} ∩ source ⁻¹' atom := by
    ext ω
    simp only [CountablePartition.fiber,result,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,
      Set.mem_singleton_iff,Prod.mk.injEq,atom]
    constructor
    · rintro ⟨hs,hv⟩
      exact ⟨hs,by rw [hs] at hv;exact hv⟩
    · rintro ⟨hs,hv⟩
      exact ⟨hs,by rw [hs];exact hv⟩
  have combined : CountablePartition.fiber (result state source output) (s,value) ∩
      remaining state source suffix ⁻¹' B=state ⁻¹' {s} ∩ source ⁻¹' event := by
    rw [fiber]
    ext ω
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,remaining,event]
    constructor
    · rintro ⟨⟨hs,hv⟩,hb⟩
      exact ⟨hs,hv,by rw [hs] at hb;exact hb⟩
    · rintro ⟨hs,hv,hb⟩
      exact ⟨⟨hs,hv⟩,by rw [hs];exact hb⟩
  have sourceAtom : μ (source ⁻¹' atom)=μ atom :=
    (Measure.map_apply sourceMeasurable atomMeasurable).symm.trans (congrArg (fun measure : Measure Ω => measure atom) sourceLaw)
  have sourceEvent : μ (source ⁻¹' event)=μ event :=
    (Measure.map_apply sourceMeasurable eventMeasurable).symm.trans (congrArg (fun measure : Measure Ω => measure event) sourceLaw)
  have branch := (branchIndependent s).measure_inter_preimage_eq_mul {value} B (measurableSet_singleton value) hB
  have suffixEvent : μ (suffix s ⁻¹' B)=μ B :=
    (Measure.map_apply (suffixMeasurable s) hB).symm.trans (congrArg (fun measure : Measure Ω => measure B) (suffixLaw s))
  change μ event=μ atom*μ (suffix s ⁻¹' B) at branch
  rw [suffixEvent] at branch
  rw [combined,stateIndependent.measure_inter_preimage_eq_mul {s} event (measurableSet_singleton s) eventMeasurable,
    sourceEvent,branch,fiber,stateIndependent.measure_inter_preimage_eq_mul {s} atom (measurableSet_singleton s) atomMeasurable,
    sourceAtom,mul_assoc]

end Stochastic.AdaptiveRegeneration
