-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.Regeneration
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
@[expose] public section
namespace Stochastic.AdaptiveRegeneration
open MeasureTheory ProbabilityTheory
variable {Ω S β : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace β]
    [Countable S] [MeasurableSingletonClass S] [Countable β] [MeasurableSingletonClass β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (state : Ω → S) (source : Ω → Ω) (output : S → Ω → β)

omit [Countable S] [Countable β] [IsProbabilityMeasure μ] in
/-- The joint state/draw atom has its exact conditional branch probability.
The branch is selected by the prior state, not by a fresh independent tag. -/
theorem result_atom (_stateMeasurable : Measurable state) (sourceMeasurable : Measurable source)
    (sourceLaw : μ.map source=μ) (stateIndependent : IndepFun state source μ)
    (outputMeasurable : ∀ s, Measurable (output s)) (s : S) (value : β) :
    μ {ω | result state source output ω=(s,value)}=μ {ω | state ω=s}*μ {ω | output s ω=value} := by
  let atom : Set Ω := {ω | output s ω=value}
  have atomMeasurable : MeasurableSet atom := (measurableSet_singleton value).preimage (outputMeasurable s)
  have he : {ω | result state source output ω=(s,value)}=state ⁻¹' {s} ∩ source ⁻¹' atom := by
    ext ω
    simp only [result,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq,atom]
    constructor
    · rintro ⟨hs,hv⟩
      exact ⟨hs,by rw [hs] at hv;exact hv⟩
    · rintro ⟨hs,hv⟩
      exact ⟨hs,by rw [hs];exact hv⟩
  rw [he,stateIndependent.measure_inter_preimage_eq_mul {s} atom (measurableSet_singleton s) atomMeasurable]
  have hs : μ (source ⁻¹' atom)=μ atom :=
    (Measure.map_apply sourceMeasurable atomMeasurable).symm.trans (congrArg (fun measure : Measure Ω => measure atom) sourceLaw)
  rw [hs]
  rfl

omit [IsProbabilityMeasure μ] in
/-- A checked old-state PMF and exact branch PMFs determine the full joint law
of the adaptively selected draw on every event. -/
theorem result_law (stateMeasurable : Measurable state) (sourceMeasurable : Measurable source)
    (sourceLaw : μ.map source=μ) (stateIndependent : IndepFun state source μ)
    (outputMeasurable : ∀ s, Measurable (output s)) (prior : PMF S) (branches : S → PMF β)
    (priorLaw : μ.map state=prior.toMeasure) (branchLaw : ∀ s, μ.map (output s)=(branches s).toMeasure) :
    μ.map (result state source output)=(prior.bind (fun s => (branches s).map (fun value => (s,value)))).toMeasure := by
  have measurableResult : Measurable (result state source output) :=
    stateMeasurable.prodMk (measurable_select state (fun s => output s ∘ source) stateMeasurable
      (fun s => (outputMeasurable s).comp sourceMeasurable))
  apply Measure.ext_of_singleton
  rintro ⟨s,value⟩
  rw [Measure.map_apply measurableResult (measurableSet_singleton (s,value))]
  change μ {ω | result state source output ω=(s,value)}=_
  rw [result_atom μ state source output stateMeasurable sourceMeasurable sourceLaw stateIndependent outputMeasurable]
  have priorAtom : μ {ω | state ω=s}=prior s :=
    (Measure.map_apply stateMeasurable (measurableSet_singleton s)).symm.trans
      ((congrArg (fun measure : Measure S => measure {s}) priorLaw).trans
        (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s)))
  have branchAtom : μ {ω | output s ω=value}=branches s value :=
    (Measure.map_apply (outputMeasurable s) (measurableSet_singleton value)).symm.trans
      ((congrArg (fun measure : Measure β => measure {value}) (branchLaw s)).trans
        (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton value)))
  rw [priorAtom,branchAtom,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (s,value))]
  classical
  simp only [PMF.bind_apply,PMF.map_apply,Prod.mk.injEq]
  have each : ∀ a : S, (∑' b : β, if s=a ∧ value=b then branches a b else 0)=
      if s=a then branches a value else 0 := by
    intro a
    by_cases h : s=a
    · simp only [h,true_and,ite_true]
      simp only [tsum_ite_eq']
    · simp only [h,false_and,ite_false,tsum_zero]
  simp_rw [each,mul_ite,mul_zero]
  simp only [tsum_ite_eq']

end Stochastic.AdaptiveRegeneration
