-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Probability
public import Stochastic.Analysis.Approximation

@[expose] public section

namespace Stochastic

open MeasureTheory
open scoped ENNReal

universe u v w z

/-- A joint law together with checked marginal laws. -/
structure Coupling {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]
    (p : Probability α) (q : Probability β) where
  joint : Probability (α × β)
  fst : joint.measure.map Prod.fst = p.measure
  snd : joint.measure.map Prod.snd = q.measure

namespace Coupling

variable {α : Type u} {β : Type v} {Ω : Type w}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

/-- Interpreting the same randomness in two ways constructs a coupling. -/
noncomputable def ofMaps (p : Probability Ω) (f : Ω → α) (g : Ω → β)
    (hf : Measurable f) (hg : Measurable g) : Coupling (p.map f hf) (p.map g hg) where
  joint := p.map (fun x => (f x, g x)) (hf.prodMk hg)
  fst := by rw [Probability.map_measure, Measure.map_map measurable_fst (hf.prodMk hg)]; rfl
  snd := by rw [Probability.map_measure, Measure.map_map measurable_snd (hf.prodMk hg)]; rfl

/-- Observable error, rather than total variation, connects finite numerical
outputs to a continuous law. Null outcomes are allowed explicitly. -/
theorem deviation_transfer {p : Probability α} {q : Probability β} (c : Coupling p q)
    (exact : α → ℝ) (approx : β → ℝ) (he : Measurable exact) (ha : Measurable approx)
    (center ε η : ℝ)
    (herror : ∀ᵐ xy ∂c.joint.measure, |approx xy.2 - exact xy.1| ≤ η) :
    q.measure {y | ε + η ≤ |approx y - center|} ≤
      p.measure {x | ε ≤ |exact x - center|} := by
  rw [← c.snd, ← c.fst,
    Measure.map_apply measurable_snd (by
      simpa only [Real.norm_eq_abs] using
        measurableSet_le measurable_const ((ha.sub_const center).norm)),
    Measure.map_apply measurable_fst (by
      simpa only [Real.norm_eq_abs] using
        measurableSet_le measurable_const ((he.sub_const center).norm))]
  apply measure_mono_ae
  filter_upwards [herror] with xy hxy
  intro hbad
  change ε + η ≤ |approx xy.2 - center| at hbad
  change ε ≤ |exact xy.1 - center|
  linarith [abs_sub_le (approx xy.2) (exact xy.1) center]

end Coupling

/-- An executable sampling request specifies its ideal law, finite code, and
a coupling certificate. The observable bound is part of the specification,
never an inferred property of a pseudo-random generator. -/
structure SamplingRequest (α : Type u) (β : Type v)
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β] where
  ideal : Probability α
  implementation : Program β
  coupling : Coupling ideal (Probability.ofProgram implementation)

end Stochastic
