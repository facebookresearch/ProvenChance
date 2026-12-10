-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Compilation
public import Stochastic.Sampling.Uniform
public import Stochastic.Sampling.Gaussian

@[expose] public section

namespace Stochastic

open MeasureTheory
open scoped ENNReal

/-- An executable sampler whose mathematical model occurs only in its type.
The coupling and observable certificate live in `Prop` and erase at runtime. -/
structure Sampler {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (ideal : Probability α) (relation : α → β → Prop) where
  program : Program β
  measurable_relation : MeasurableSet {xy : α × β | relation xy.1 xy.2}
  certificate : ∃ c : Coupling ideal (Probability.ofProgram program),
    ∀ᵐ xy ∂c.joint.measure, relation xy.1 xy.2

/-- A sampler with explicit unsuccessful-output mass. The success relation
alone cannot bound failure, so the failure allowance is part of this type. -/
structure PartialSampler {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace (Option β)] [MeasurableSingletonClass (Option β)]
    (ideal : Probability α) (relation : α → Option β → Prop) (allowance : ENNReal)
    extends Sampler ideal relation where
  failure_bound : program.law none ≤ allowance

namespace Sampler

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSpace δ]
  [MeasurableSingletonClass δ]

noncomputable def coupling {p : Probability α} {relation : α → β → Prop}
    (sampler : Sampler p relation) : Coupling p (Probability.ofProgram sampler.program) :=
  sampler.certificate.choose

theorem coupling_related {p : Probability α} {relation : α → β → Prop}
    (sampler : Sampler p relation) :
    ∀ᵐ xy ∂sampler.coupling.joint.measure, relation xy.1 xy.2 := sampler.certificate.choose_spec

@[macro_inline] def transport {p q : Probability α} {relation : α → β → Prop}
    (sampler : Sampler p relation) (h : p = q) : Sampler q relation where
  program := sampler.program
  measurable_relation := sampler.measurable_relation
  certificate := by
    cases h
    exact sampler.certificate

omit [MeasurableSingletonClass β] [MeasurableSingletonClass δ] in
theorem pair_relation_measurable {relation : α → β → Prop} {otherRelation : γ → δ → Prop}
    (h : MeasurableSet {xy : α × β | relation xy.1 xy.2})
    (hother : MeasurableSet {xy : γ × δ | otherRelation xy.1 xy.2}) :
    MeasurableSet {xy : (α × γ) × (β × δ) | relation xy.1.1 xy.2.1 ∧
      otherRelation xy.1.2 xy.2.2} := by
  have h1 := h.preimage (by fun_prop : Measurable
    (fun xy : (α × γ) × (β × δ) => (xy.1.1, xy.2.1)))
  have h2 := hother.preimage (by fun_prop : Measurable
    (fun xy : (α × γ) × (β × δ) => (xy.1.2, xy.2.2)))
  exact h1.inter h2

@[macro_inline] def map (resultRelation : γ → δ → Prop)
    {p : Probability α} {relation : α → β → Prop} (sampler : Sampler p relation)
    (f : α → γ) (g : β → δ) (hf : Measurable f) (hg : Measurable g)
    (hm : MeasurableSet {xy : γ × δ | resultRelation xy.1 xy.2})
    (hrel : ∀ x y, relation x y → resultRelation (f x) (g y)) :
    Sampler (p.map f hf) resultRelation where
  program := sampler.program.map g
  measurable_relation := hm
  certificate := by
    rcases sampler.certificate with ⟨c, hc⟩
    let mapped := c.map f g hf hg
    refine ⟨{ joint := mapped.joint, fst := mapped.fst, snd := ?_ }, ?_⟩
    · rw [mapped.snd]
      change sampler.program.law.toMeasure.map g = (sampler.program.map g).law.toMeasure
      rw [Program.law_map]
      exact PMF.toMeasure_map g _ hg
    · change ∀ᵐ xy ∂c.joint.measure.map (Prod.map f g), resultRelation xy.1 xy.2
      rw [ae_map_iff (hf.prodMap hg).aemeasurable hm]
      exact hc.mono (fun xy hxy => hrel xy.1 xy.2 hxy)

@[macro_inline] def map_native {p : Probability α} {relation : α → β → Prop} (sampler : Sampler p relation)
    (g : β → δ) (hg : Measurable g) (resultRelation : α → δ → Prop)
    (hm : MeasurableSet {xy : α × δ | resultRelation xy.1 xy.2})
    (hrel : ∀ x y, relation x y → resultRelation x (g y)) : Sampler p resultRelation where
  program := sampler.program.map g
  measurable_relation := hm
  certificate := by
    rcases sampler.certificate with ⟨c, hc⟩
    let mapped := c.map id g measurable_id hg
    refine ⟨{ joint := mapped.joint, fst := ?_, snd := ?_ }, ?_⟩
    · rw [mapped.fst]
      exact Measure.map_id
    · rw [mapped.snd]
      change sampler.program.law.toMeasure.map g = (sampler.program.map g).law.toMeasure
      rw [Program.law_map]
      exact PMF.toMeasure_map g _ hg
    · change ∀ᵐ xy ∂c.joint.measure.map (Prod.map id g), resultRelation xy.1 xy.2
      rw [ae_map_iff (measurable_id.prodMap hg).aemeasurable hm]
      exact hc.mono (fun xy hxy => hrel xy.1 xy.2 hxy)

@[macro_inline] def pair {p : Probability α} {q : Probability γ}
    {relation : α → β → Prop} {otherRelation : γ → δ → Prop}
    (sampler : Sampler p relation) (other : Sampler q otherRelation) :
    Sampler (p.pair q) (fun (x : α × γ) (y : β × δ) => relation x.1 y.1 ∧ otherRelation x.2 y.2) where
  program := sampler.program.pair other.program
  measurable_relation := pair_relation_measurable sampler.measurable_relation other.measurable_relation
  certificate := by
    rcases sampler.certificate with ⟨c, hc⟩
    rcases other.certificate with ⟨d, hd⟩
    let paired := c.pair d
    refine ⟨{ joint := paired.joint, fst := paired.fst, snd := ?_ }, ?_⟩
    · rw [paired.snd]
      exact (Program.pair_measure _ _).symm
    · change ∀ᵐ xy ∂(c.joint.measure.prod d.joint.measure).map
        (fun xy => ((xy.1.1, xy.2.1), (xy.1.2, xy.2.2))),
        relation xy.1.1 xy.2.1 ∧ otherRelation xy.1.2 xy.2.2
      rw [ae_map_iff (by fun_prop)
        (pair_relation_measurable sampler.measurable_relation other.measurable_relation)]
      change ∀ᵐ xy ∂c.joint.measure.prod d.joint.measure,
        relation xy.1.1 xy.1.2 ∧ otherRelation xy.2.1 xy.2.2
      have hprod : MeasurableSet {xy : (α × β) × (γ × δ) |
          relation xy.1.1 xy.1.2 ∧ otherRelation xy.2.1 xy.2.2} :=
        (sampler.measurable_relation.preimage measurable_fst).inter
          (other.measurable_relation.preimage measurable_snd)
      rw [Measure.ae_prod_iff_ae_ae hprod]
      exact hc.mono (fun xy hxy => hd.mono (fun zw hzw => ⟨hxy, hzw⟩))

/-- The executable field is separate from the ideal continuation. A proof
must provide a measurable family of conditional couplings and its error law.
This covers state-dependent parameters, branching, and finite adaptive loops. -/
structure Continuation {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (ideal : α → Probability γ) (relation : α → β → Prop) (resultRelation : γ → δ → Prop) where
  program : β → Program δ
  measurable_program : Measurable (fun b => (program b).law.toMeasure)
  certificate : ∃ family : (xy : α × β) →
      Coupling (ideal xy.1) (Probability.ofProgram (program xy.2)),
    Measurable (fun xy => (family xy).joint.measure) ∧
      ∀ xy, relation xy.1 xy.2 → ∀ᵐ zw ∂(family xy).joint.measure, resultRelation zw.1 zw.2

theorem ae_bind_of_ae {μ : Measure α} {next : α → Measure γ} {predicate : γ → Prop}
    (hm : Measurable next) (hp : MeasurableSet {y | predicate y})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂next x, predicate y) :
    ∀ᵐ y ∂μ.bind next, predicate y := by
  have hpn : MeasurableSet {y | ¬predicate y} := hp.compl
  rw [ae_iff, Measure.bind_apply hpn hm.aemeasurable]
  calc
    _ = ∫⁻ _x, (0 : ℝ≥0∞) ∂μ := lintegral_congr_ae (h.mono (fun _ hx => ae_iff.mp hx))
    _ = 0 := lintegral_zero

@[macro_inline] def bind {p : Probability α} {relation : α → β → Prop} (sampler : Sampler p relation)
    (idealNext : α → Probability γ) (hm : Measurable (fun a => (idealNext a).measure))
    (resultRelation : γ → δ → Prop)
    (hr : MeasurableSet {zw : γ × δ | resultRelation zw.1 zw.2})
    (next : Continuation idealNext relation resultRelation) :
    Sampler (p.bind idealNext hm) resultRelation where
  program := sampler.program.bind next.program
  measurable_relation := hr
  certificate := by
    rcases sampler.certificate with ⟨c, hc⟩
    rcases next.certificate with ⟨family, hfamily, hrelated⟩
    let source : SamplingRequest α β := ⟨p, sampler.program, c⟩
    let continuation : SamplingRequest.Continuation α β γ δ :=
      ⟨idealNext, next.program, family, hm, next.measurable_program, hfamily⟩
    refine ⟨(source.bind continuation).coupling, ?_⟩
    change ∀ᵐ zw ∂c.joint.measure.bind (fun xy => (family xy).joint.measure),
      resultRelation zw.1 zw.2
    exact ae_bind_of_ae hfamily hr (hc.mono (fun xy hxy => hrelated xy hxy))

def uniform (n : Nat) (hn : 0 < n) : Sampler Probability.uniformUnit
    (fun (x : ℝ) (q : ℚ) => |(q : ℝ)-x| ≤ (n : ℝ)⁻¹) where
  program := UnitUniform.implementation n hn
  measurable_relation := by stoch_measurability
  certificate := ⟨UnitUniform.coupling n hn, UnitUniform.coupling_error n hn⟩

def normal (n : Nat) (hn : 0 < n) (points : Array GaussianBounds.Point) (radius : ℚ) :
    Sampler (Probability.normal 0 1)
      (fun x q => ∀ value : ℚ, q = some value → |(value : ℝ)-x| ≤ (radius : ℝ)) where
  program := GaussianSampler.implementation n hn points radius
  measurable_relation := by stoch_measurability
  certificate := ⟨GaussianSampler.coupling n hn points radius,
    GaussianSampler.coupling_error n hn points radius⟩

/-- A coarse reference profile for small exact-law inspections. The full-word
default is `standardNormal`, constructed from a checked sparse table. -/
def referenceNormal := normal 64 (by decide) GaussianSampler.defaultPoints (1/4)

end Sampler

end Stochastic
