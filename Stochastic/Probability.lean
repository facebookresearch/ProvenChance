-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Measurability
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
Normalized probability computations on arbitrary measurable spaces. Bind carries
a measurability certificate, including for continuous sampling. No unrestricted
Monad instance conceals that obligation.
-/

namespace Stochastic

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u v w z

structure Probability (α : Type u) [MeasurableSpace α] where
  measure : Measure α
  normalized : IsProbabilityMeasure measure

namespace Probability

variable {α : Type u} {β : Type v} {γ : Type w} {Ω : Type z}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]

instance (p : Probability α) : IsProbabilityMeasure p.measure := p.normalized

@[ext] theorem ext {p q : Probability α} (h : p.measure = q.measure) : p = q := by
  cases p
  cases q
  cases h
  rfl

noncomputable def pure (value : α) : Probability α := ⟨Measure.dirac value, inferInstance⟩

noncomputable def ofMeasure (μ : Measure α) [IsProbabilityMeasure μ] : Probability α :=
  ⟨μ, inferInstance⟩

noncomputable def ofProgram [MeasurableSingletonClass α] (p : Program α) : Probability α :=
  ofMeasure p.law.toMeasure

noncomputable def map (p : Probability α) (f : α → β) (_hf : Measurable f) : Probability β :=
  ⟨p.measure.map f, inferInstance⟩

noncomputable def bind (p : Probability α) (next : α → Probability β)
    (hnext : Measurable (fun a => (next a).measure)) : Probability β where
  measure := p.measure.bind (fun a => (next a).measure)
  normalized := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hnext.aemeasurable]
    simp

noncomputable def pair (p : Probability α) (q : Probability β) : Probability (α × β) :=
  ⟨p.measure.prod q.measure, inferInstance⟩

@[simp] theorem pair_measure (p : Probability α) (q : Probability β) :
    (p.pair q).measure = p.measure.prod q.measure := rfl

@[simp] theorem pure_measure (a : α) : (pure a).measure = Measure.dirac a := rfl
@[simp] theorem map_measure (p : Probability α) (f : α → β) (hf : Measurable f) :
    (p.map f hf).measure = p.measure.map f := rfl
@[simp] theorem bind_measure (p : Probability α) (next : α → Probability β)
    (hnext : Measurable (fun a => (next a).measure)) :
    (p.bind next hnext).measure = p.measure.bind (fun a => (next a).measure) := rfl

@[fun_prop] theorem measurable_pure (f : Ω → α) (hf : Measurable f) :
    Measurable (fun x => (pure (f x)).measure) := Measure.measurable_dirac.comp hf

@[fun_prop] theorem measurable_map (p : Ω → Probability α) (f : α → β)
    (hf : Measurable f) (hp : Measurable (fun x => (p x).measure)) :
    Measurable (fun x => ((p x).map f hf).measure) :=
  (Measure.measurable_map f hf).comp hp

/-- Measurability of a map that also uses the outside parameter. -/
@[fun_prop] theorem measurable_map_param (p : Ω → Probability α) (f : Ω → α → β)
    (hbody : ∀ x, Measurable (f x))
    (hp : Measurable (fun x => (p x).measure))
    (hf : Measurable (fun xa : Ω × α => f xa.1 xa.2)) :
    Measurable (fun x => ((p x).map (f x) (hbody x)).measure) := by
  let κ : Kernel Ω α := ⟨fun x => (p x).measure, hp⟩
  let _ : IsMarkovKernel κ := ⟨fun x => (p x).normalized⟩
  let combined := (Kernel.id ×ₖ κ).map (fun xa => f xa.1 xa.2)
  have heq (x : Ω) : combined x = ((p x).map (f x) (hbody x)).measure := by
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hf measurable_prodMk_left]
    rfl
  have hm : Measurable (fun x => combined x) := combined.measurable
  rw [show (fun x => combined x) = (fun x => ((p x).map (f x) (hbody x)).measure)
    from funext heq] at hm
  exact hm

/-- Joint measurability is required when both the source and the continuation
depend on an outside parameter. This is the certificate used by nested blocks. -/
@[fun_prop] theorem measurable_bind (p : Ω → Probability α) (next : Ω → α → Probability β)
    (hbody : ∀ x, Measurable (fun a => (next x a).measure))
    (hp : Measurable (fun x => (p x).measure))
    (hn : Measurable (fun xa : Ω × α => (next xa.1 xa.2).measure)) :
    Measurable (fun x => ((p x).bind (next x) (hbody x)).measure) := by
  let κ : Kernel Ω α := ⟨fun x => (p x).measure, hp⟩
  let η : Kernel (Ω × α) β := ⟨fun xa => (next xa.1 xa.2).measure, hn⟩
  let _ : IsMarkovKernel κ := ⟨fun x => (p x).normalized⟩
  let _ : IsMarkovKernel η := ⟨fun xa => (next xa.1 xa.2).normalized⟩
  let combined := η ∘ₖ (Kernel.id ×ₖ κ)
  have heq (x : Ω) : combined x = ((p x).bind (next x) (hbody x)).measure := by
    rw [Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.bind_map measurable_prodMk_left.aemeasurable η.measurable.aemeasurable]
    rfl
  have hm : Measurable (fun x => combined x) := combined.measurable
  rw [show (fun x => combined x) = (fun x => ((p x).bind (next x) (hbody x)).measure)
    from funext heq] at hm
  exact hm

@[simp] theorem pure_bind (a : α) (next : α → Probability β)
    (hn : Measurable (fun a => (next a).measure)) : (pure a).bind next hn = next a := by
  apply Probability.ext
  exact Measure.dirac_bind hn a

@[simp] theorem bind_pure (p : Probability α) :
    p.bind pure (measurable_pure id measurable_id) = p := by
  apply Probability.ext
  exact Measure.bind_dirac

theorem bind_assoc (p : Probability α) (next : α → Probability β)
    (last : β → Probability γ) (hn : Measurable (fun a => (next a).measure))
    (hl : Measurable (fun b => (last b).measure)) :
    (p.bind next hn).bind last hl =
      p.bind (fun a => (next a).bind last hl) ((Measure.measurable_bind' hl).comp hn) := by
  apply Probability.ext
  exact Measure.bind_bind hn.aemeasurable hl.aemeasurable

theorem map_eq_bind (p : Probability α) (f : α → β) (hf : Measurable f) :
    p.map f hf = p.bind (fun a => pure (f a)) (measurable_pure f hf) := by
  apply Probability.ext
  exact (Measure.bind_dirac_eq_map _ hf).symm

noncomputable def joint (p : Probability α) (next : α → Probability β)
    (hn : Measurable (fun a => (next a).measure)) : Probability (α × β) :=
  ⟨p.measure ⊗ₘ (⟨fun a => (next a).measure, hn⟩ : Kernel α β), by
    let κ : Kernel α β := ⟨fun a => (next a).measure, hn⟩
    let _ : IsMarkovKernel κ := ⟨fun a => (next a).normalized⟩
    change IsProbabilityMeasure (p.measure ⊗ₘ κ)
    infer_instance⟩

@[simp] theorem joint_fst (p : Probability α) (next : α → Probability β)
    (hn : Measurable (fun a => (next a).measure)) : (p.joint next hn).measure.fst = p.measure := by
  let κ : Kernel α β := ⟨fun a => (next a).measure, hn⟩
  let _ : IsMarkovKernel κ := ⟨fun a => (next a).normalized⟩
  exact Measure.fst_compProd p.measure κ

@[simp] theorem joint_snd (p : Probability α) (next : α → Probability β)
    (hn : Measurable (fun a => (next a).measure)) :
    (p.joint next hn).measure.snd = (p.bind next hn).measure := by
  let κ : Kernel α β := ⟨fun a => (next a).measure, hn⟩
  let _ : IsMarkovKernel κ := ⟨fun a => (next a).normalized⟩
  exact Measure.snd_compProd p.measure κ

/-- Lebesgue-uniform sampling on the half-open unit interval. -/
noncomputable def uniformUnit : Probability ℝ where
  measure := volume.restrict (Set.Ico 0 1)
  normalized := by constructor; simp

/-- A continuous normal law, including its zero-variance Dirac case. -/
noncomputable def normal (mean : ℝ) (variance : ℝ≥0) : Probability ℝ :=
  ofMeasure (gaussianReal mean variance)

@[fun_prop] theorem measurable_normal (mean : Ω → ℝ) (variance : Ω → ℝ≥0)
    (hm : Measurable mean) (hv : Measurable variance) :
    Measurable (fun x => (normal (mean x) (variance x)).measure) :=
  measurable_gaussianReal.comp (hm.prodMk hv)

end Probability

declare_syntax_cat probabilitySeq
syntax "return " term : probabilitySeq
syntax ident " ← " term "; " probabilitySeq : probabilitySeq
syntax "let " ident " := " term "; " probabilitySeq : probabilitySeq
syntax "prob " "do " probabilitySeq : term

macro_rules
  | `(prob do return $value:term) => `(Stochastic.Probability.pure $value)
  | `(prob do $name:ident ← $source:term; return $value:term) =>
      `(Stochastic.Probability.map $source (fun $name => $value) (by fun_prop))
  | `(prob do $name:ident ← $source:term; $rest:probabilitySeq) =>
      `(Stochastic.Probability.bind $source (fun $name => prob do $rest)
        (by first | fun_prop | stoch_measurability))
  | `(prob do let $name:ident := $value:term; $rest:probabilitySeq) =>
      `(let $name := $value; prob do $rest)

end Stochastic
