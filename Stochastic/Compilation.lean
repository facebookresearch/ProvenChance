-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Coupling
public import Stochastic.Expectation
public import Stochastic.Optional

@[expose] public section

namespace Stochastic

open MeasureTheory
open scoped BigOperators ENNReal

namespace Program

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Finite executable bind is the same measure bind used by continuous models. -/
theorem bind_measure (p : Program α) (next : α → Program β)
    (hm : Measurable (fun a => (next a).law.toMeasure)) :
    (p.bind next).law.toMeasure = p.law.toMeasure.bind (fun a => (next a).law.toMeasure) := by
  induction p with
  | pure a => simp only [pure_bind, law_pure, PMF.toMeasure_pure, Measure.dirac_bind hm]
  | draw n hn choices ih =>
    rw [draw_bind, draw_measure, draw_measure]
    simp only [← Measure.sum_fintype]
    rw [Measure.bind_sum _ _ hm.aemeasurable, Measure.sum_fintype, Measure.sum_fintype]
    simp only [Measure.bind_smul _ _ hm.aemeasurable, ← ih]

theorem pair_measure (p : Program α) (q : Program β) :
    (p.pair q).law.toMeasure = p.law.toMeasure.prod q.law.toMeasure := by
  have hm : Measurable (fun a : α => (q.map (Prod.mk a)).law.toMeasure) := by
    simp only [law_map, ← PMF.toMeasure_map (Prod.mk (α := α) _) q.law measurable_prodMk_left]
    exact Measurable.map_prodMk_left
  rw [pair, joint, bind_measure _ _ hm]
  simp only [law_map, ← PMF.toMeasure_map _ _ measurable_prodMk_left]
  exact (Measure.prod_eq_of_sfinite _ _).symm

end Program

namespace Probability

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem pair_eq_bind (p : Probability α) (q : Probability β) :
    p.pair q = p.bind (fun a => q.map (Prod.mk a) measurable_prodMk_left)
      Measurable.map_prodMk_left := by
  apply Probability.ext
  exact Measure.prod_eq_of_sfinite _ _

end Probability

namespace Coupling

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

noncomputable def map {p : Probability α} {q : Probability β} (c : Coupling p q)
    (f : α → γ) (g : β → δ) (hf : Measurable f) (hg : Measurable g) :
    Coupling (p.map f hf) (q.map g hg) where
  joint := c.joint.map (Prod.map f g) (hf.prodMap hg)
  fst := by
    rw [Probability.map_measure, Measure.map_map measurable_fst (hf.prodMap hg)]
    change c.joint.measure.map (f ∘ Prod.fst) = p.measure.map f
    rw [← Measure.map_map hf measurable_fst, c.fst]
  snd := by
    rw [Probability.map_measure, Measure.map_map measurable_snd (hf.prodMap hg)]
    change c.joint.measure.map (g ∘ Prod.snd) = q.measure.map g
    rw [← Measure.map_map hg measurable_snd, c.snd]

noncomputable def pair {p : Probability α} {q : Probability β}
    {r : Probability γ} {s : Probability δ} (c : Coupling p q) (d : Coupling r s) :
    Coupling (p.pair r) (q.pair s) where
  joint := (c.joint.pair d.joint).map
    (fun xy => ((xy.1.1, xy.2.1), (xy.1.2, xy.2.2))) (by fun_prop)
  fst := by
    rw [Probability.map_measure, Measure.map_map measurable_fst (by fun_prop)]
    change (c.joint.measure.prod d.joint.measure).map (Prod.map Prod.fst Prod.fst) =
      p.measure.prod r.measure
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst, c.fst, d.fst]
  snd := by
    rw [Probability.map_measure, Measure.map_map measurable_snd (by fun_prop)]
    change (c.joint.measure.prod d.joint.measure).map (Prod.map Prod.snd Prod.snd) =
      q.measure.prod s.measure
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_snd, c.snd, d.snd]

end Coupling

namespace SamplingRequest

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSpace δ]
  [MeasurableSingletonClass δ]

noncomputable def map (request : SamplingRequest α β) (f : α → γ) (g : β → δ)
    (hf : Measurable f) (hg : Measurable g) : SamplingRequest γ δ where
  ideal := request.ideal.map f hf
  implementation := request.implementation.map g
  coupling := by
    have hc := request.coupling.map f g hf hg
    have he : (Probability.ofProgram request.implementation).map g hg =
        Probability.ofProgram (request.implementation.map g) := by
      apply Probability.ext
      change request.implementation.law.toMeasure.map g =
        (request.implementation.map g).law.toMeasure
      rw [Program.law_map]
      exact PMF.toMeasure_map g _ hg
    rw [he] at hc
    exact hc

noncomputable def pair (request : SamplingRequest α β) (other : SamplingRequest γ δ) :
    SamplingRequest (α × γ) (β × δ) where
  ideal := request.ideal.pair other.ideal
  implementation := request.implementation.pair other.implementation
  coupling := by
    have hc := request.coupling.pair other.coupling
    have he : (Probability.ofProgram request.implementation).pair
        (Probability.ofProgram other.implementation) =
        Probability.ofProgram (request.implementation.pair other.implementation) := by
      apply Probability.ext
      exact (Program.pair_measure _ _).symm
    rw [he] at hc
    exact hc

/-- An adaptive continuation must supply a jointly measurable family of
couplings. Its ideal marginal depends on the ideal state, and its executable
marginal on the executable state. Those conditions prohibit hidden cross-use. -/
structure Continuation (α β γ δ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSingletonClass δ] where
  ideal : α → Probability γ
  implementation : β → Program δ
  coupled : (xy : α × β) → Coupling (ideal xy.1) (Probability.ofProgram (implementation xy.2))
  measurable_ideal : Measurable (fun a => (ideal a).measure)
  measurable_implementation : Measurable (fun b => (implementation b).law.toMeasure)
  measurable_joint : Measurable (fun xy => (coupled xy).joint.measure)

noncomputable def bind (request : SamplingRequest α β) (next : Continuation α β γ δ) :
    SamplingRequest γ δ where
  ideal := request.ideal.bind next.ideal next.measurable_ideal
  implementation := request.implementation.bind next.implementation
  coupling :=
    { joint := request.coupling.joint.bind (fun xy => (next.coupled xy).joint) next.measurable_joint
      fst := by
        rw [Probability.bind_measure, Measure.map_bind next.measurable_joint.aemeasurable
          measurable_fst.aemeasurable]
        simp only [(next.coupled _).fst]
        rw [← Measure.bind_map measurable_fst.aemeasurable next.measurable_ideal.aemeasurable,
          request.coupling.fst]
        rfl
      snd := by
        rw [Probability.bind_measure, Measure.map_bind next.measurable_joint.aemeasurable
          measurable_snd.aemeasurable]
        simp only [(next.coupled _).snd]
        change (request.coupling.joint.measure.bind fun a => (next.implementation a.2).law.toMeasure) =
          (request.implementation.bind next.implementation).law.toMeasure
        rw [← Measure.bind_map measurable_snd.aemeasurable next.measurable_implementation.aemeasurable,
          request.coupling.snd]
        exact (Program.bind_measure _ _ next.measurable_implementation).symm }

end SamplingRequest

end Stochastic
