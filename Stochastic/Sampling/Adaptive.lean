-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.Certified

@[expose] public section

namespace Stochastic.Sampler

open MeasureTheory

variable {α β γ δ ε ζ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace ε] [MeasurableSpace ζ]
  [MeasurableSingletonClass δ] [MeasurableSingletonClass ζ]

/-- A common noise coupling can be transformed using the ideal state on one
side and the decoded native state on the other. No independence of the
resulting state-dependent samples is assumed. -/
noncomputable def noiseCoupling {q : Probability γ} {noiseRelation : γ → δ → Prop}
    (noise : Sampler q noiseRelation) (f : α → γ → ε) (g : β → δ → ζ)
    (hf : ∀ a, Measurable (f a)) (hg : ∀ b, Measurable (g b)) (xy : α × β) :
    Coupling (q.map (f xy.1) (hf xy.1))
      (Probability.ofProgram (noise.program.map (g xy.2))) where
  joint := (noise.coupling.map (f xy.1) (g xy.2) (hf xy.1) (hg xy.2)).joint
  fst := (noise.coupling.map (f xy.1) (g xy.2) (hf xy.1) (hg xy.2)).fst
  snd := by
    rw [(noise.coupling.map (f xy.1) (g xy.2) (hf xy.1) (hg xy.2)).snd]
    change noise.program.law.toMeasure.map (g xy.2) = (noise.program.map (g xy.2)).law.toMeasure
    rw [Program.law_map]
    exact PMF.toMeasure_map _ _ (hg xy.2)

theorem noiseCoupling_measurable {q : Probability γ} {noiseRelation : γ → δ → Prop}
    (noise : Sampler q noiseRelation) (f : α → γ → ε) (g : β → δ → ζ)
    (hf : ∀ a, Measurable (f a)) (hg : ∀ b, Measurable (g b))
    (hfj : Measurable (fun ax : α × γ => f ax.1 ax.2))
    (hgj : Measurable (fun bv : β × δ => g bv.1 bv.2)) :
    Measurable (fun xy => (noiseCoupling noise f g hf hg xy).joint.measure) := by
  change Measurable (fun xy : α × β =>
    (noise.coupling.joint.map (fun zw : γ × δ => (f xy.1 zw.1, g xy.2 zw.2))
      ((hf xy.1).prodMap (hg xy.2))).measure)
  apply Probability.measurable_map_param
  · exact measurable_const
  · have hl : Measurable (fun p : (α × β) × (γ × δ) => (p.1.1, p.2.1)) := by fun_prop
    have hr : Measurable (fun p : (α × β) × (γ × δ) => (p.1.2, p.2.2)) := by fun_prop
    exact (hfj.comp hl).prodMk (hgj.comp hr)

omit [MeasurableSingletonClass ζ] in
theorem noise_program_measurable (program : Program δ) (g : β → δ → ζ)
    (hg : ∀ b, Measurable (g b))
    (hgj : Measurable (fun bv : β × δ => g bv.1 bv.2)) :
    Measurable (fun b => (program.map (g b)).law.toMeasure) := by
  have hm := Probability.measurable_map_param
    (fun _b : β => Probability.ofProgram program) g hg measurable_const hgj
  have he (b : β) : ((Probability.ofProgram program).map (g b) (hg b)).measure =
      (program.map (g b)).law.toMeasure := by
    change program.law.toMeasure.map (g b) = _
    rw [Program.law_map]
    exact PMF.toMeasure_map _ _ (hg b)
  simpa only [he] using hm

/-- A computable adaptive continuation driven by fresh certified noise.
Joint measurability and the pointwise error rule establish its conditional
coupling automatically; the real model and all proofs erase at execution. -/
@[macro_inline] def Continuation.fromNoise {q : Probability γ}
    {relation : α → β → Prop} {noiseRelation : γ → δ → Prop}
    (noise : Sampler q noiseRelation) (f : α → γ → ε) (g : β → δ → ζ)
    (hf : ∀ a, Measurable (f a)) (hg : ∀ b, Measurable (g b))
    (hfj : Measurable (fun ax : α × γ => f ax.1 ax.2))
    (hgj : Measurable (fun bv : β × δ => g bv.1 bv.2))
    (resultRelation : ε → ζ → Prop)
    (hr : MeasurableSet {zw : ε × ζ | resultRelation zw.1 zw.2})
    (hrel : ∀ a b x y, relation a b → noiseRelation x y → resultRelation (f a x) (g b y)) :
    Continuation (fun a => q.map (f a) (hf a)) relation resultRelation where
  program := fun b => noise.program.map (g b)
  measurable_program := noise_program_measurable noise.program g hg hgj
  certificate := by
    refine ⟨noiseCoupling noise f g hf hg, noiseCoupling_measurable noise f g hf hg hfj hgj, ?_⟩
    intro xy hxy
    change ∀ᵐ zw ∂noise.coupling.joint.measure.map (Prod.map (f xy.1) (g xy.2)),
      resultRelation zw.1 zw.2
    rw [ae_map_iff ((hf xy.1).prodMap (hg xy.2)).aemeasurable hr]
    exact noise.coupling_related.mono (fun zw hzw => hrel xy.1 xy.2 zw.1 zw.2 hxy hzw)

end Stochastic.Sampler
