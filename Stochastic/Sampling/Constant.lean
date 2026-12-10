-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.Certified

@[expose] public section

namespace Stochastic.Sampler

open MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- A deterministic executable value can approximate a varying ideal value
when its stated relation holds almost everywhere. It consumes no randomness. -/
@[macro_inline] def constant {p : Probability α} (relation : α → β → Prop) (value : β)
    (hr : MeasurableSet {xy : α × β | relation xy.1 xy.2})
    (h : ∀ᵐ x ∂p.measure, relation x value) : Sampler p relation where
  program := Program.pure value
  measurable_relation := hr
  certificate := by
    let joint := p.map (fun x => (x, value)) (measurable_id.prodMk measurable_const)
    refine ⟨{ joint := joint, fst := ?_, snd := ?_ }, ?_⟩
    · change (p.measure.map (fun x => (x, value))).map Prod.fst = p.measure
      rw [Measure.map_map measurable_fst (by fun_prop : Measurable (fun x : α => (x, value)))]
      exact Measure.map_id
    · change (p.measure.map (fun x => (x, value))).map Prod.snd = (Program.pure value).law.toMeasure
      rw [Measure.map_map measurable_snd (by fun_prop : Measurable (fun x : α => (x, value)))]
      change p.measure.map (fun _ => value) = (Program.pure value).law.toMeasure
      rw [Measure.map_const, measure_univ, one_smul, Program.law_pure, PMF.toMeasure_pure]
    · change ∀ᵐ xy ∂p.measure.map (fun x => (x, value)), relation xy.1 xy.2
      rw [ae_map_iff (by fun_prop : Measurable (fun x : α => (x, value))).aemeasurable hr]
      exact h

/-- Exact finite code embeds into the compiler without altering its law. -/
def fromProgram [Countable β] (p : Program β) :
    Sampler (Probability.ofProgram p) (fun x y => x = y) where
  program := p
  measurable_relation := MeasurableSet.of_discrete
  certificate := by
    let joint := (Probability.ofProgram p).map (fun x => (x, x)) (measurable_id.prodMk measurable_id)
    refine ⟨{ joint := joint, fst := ?_, snd := ?_ }, ?_⟩
    · change (p.law.toMeasure.map (fun x => (x, x))).map Prod.fst = p.law.toMeasure
      rw [Measure.map_map measurable_fst (by fun_prop : Measurable (fun x : β => (x, x)))]
      exact Measure.map_id
    · change (p.law.toMeasure.map (fun x => (x, x))).map Prod.snd = p.law.toMeasure
      rw [Measure.map_map measurable_snd (by fun_prop : Measurable (fun x : β => (x, x)))]
      exact Measure.map_id
    · change ∀ᵐ xy ∂p.law.toMeasure.map (fun x => (x, x)), xy.1 = xy.2
      rw [ae_map_iff (by fun_prop : Measurable (fun x : β => (x, x))).aemeasurable
        MeasurableSet.of_discrete]
      exact Filter.Eventually.of_forall (fun _ => rfl)

end Stochastic.Sampler
