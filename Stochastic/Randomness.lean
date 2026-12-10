-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Tape
public import Stochastic.Coupling
public import Stochastic.RuntimeLaw
public import Stochastic.Sampling.Rejection
public import Stochastic.Optional

@[expose] public section

namespace Stochastic

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u v

/-- A generator's joint word law is a separate contract. Matching single-word
marginals alone does not justify independence of a stream. -/
structure WordSource (Ω : Type u) [MeasurableSpace Ω] (words : Nat) where
  probability : Probability Ω
  positive : 0 < words
  stream : Ω → Nat → Fin words
  measurable_stream : Measurable stream
  joint_law : probability.measure.map stream =
    Tape.law (Probability.ofProgram (Program.uniform words positive))

namespace WordSource

noncomputable def ideal (words : Nat) (hw : 0 < words) : WordSource (Nat → Fin words) words where
  probability := Probability.ofMeasure (Tape.law (Probability.ofProgram (Program.uniform words hw)))
  positive := hw
  stream := id
  measurable_stream := measurable_id
  joint_law := Measure.map_id

theorem prefix_law {Ω : Type u} [MeasurableSpace Ω] {words : Nat}
    (source : WordSource Ω words) (n : Nat) :
    source.probability.measure.map (fun ω => Tape.take n (source.stream ω)) =
      (Program.iid n (Program.uniform words source.positive)).law.toMeasure := by
  rw [show (fun ω => Tape.take n (source.stream ω)) = Tape.take n ∘ source.stream from rfl,
    ← Measure.map_map (Tape.measurable_prefix n) source.measurable_stream,
    source.joint_law, Tape.program_prefix_law]

end WordSource

/-- A one-sided event bound records implementation error or generator-law
discrepancy. It can be supplied from a proved coupling or a distributional model. -/
structure LawEnvelope {α : Type u} [MeasurableSpace α] (actual ideal : Probability α)
    (δ : ENNReal) : Prop where
  event_bound : ∀ s : Set α, MeasurableSet s → actual.measure s ≤ ideal.measure s + δ

namespace LawEnvelope

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

theorem exact (p : Probability α) : LawEnvelope p p 0 := ⟨fun _ _ => by simp⟩

theorem universal (actual ideal : Probability α) : LawEnvelope actual ideal 1 := by
  constructor
  intro s _
  calc
    actual.measure s ≤ actual.measure Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ
    _ ≤ ideal.measure s + 1 := le_add_self

theorem map {actual ideal : Probability α} {δ : ENNReal}
    (h : LawEnvelope actual ideal δ) (f : α → β) (hf : Measurable f) :
    LawEnvelope (actual.map f hf) (ideal.map f hf) δ := by
  constructor
  intro s hs
  rw [Probability.map_measure, Probability.map_measure, Measure.map_apply hf hs,
    Measure.map_apply hf hs]
  exact h.event_bound _ (hf hs)

theorem trans {p q r : Probability α} {δ ε : ENNReal}
    (h : LawEnvelope p q δ) (k : LawEnvelope q r ε) : LawEnvelope p r (δ+ε) := by
  constructor
  intro s hs
  calc
    p.measure s ≤ q.measure s + δ := h.event_bound s hs
    _ ≤ (r.measure s + ε) + δ := by
      simpa only [add_comm] using add_le_add_right (k.event_bound s hs) δ
    _ = r.measure s + (δ+ε) := by ac_rfl

end LawEnvelope

instance : MeasurableSpace Generator := ⊤
instance : DiscreteMeasurableSpace Generator := ⟨fun _ => trivial⟩

namespace Program

variable {α : Type u} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Randomizing the seed gives a precise execution law. A fixed seed is its
Dirac special case. Sampler failures retain mass as `none`. -/
noncomputable def executionLaw (p : Program α) (seed : Probability Generator) (attempts : Nat) :
    Probability (Option α) :=
  seed.map (fun g => (p.run g attempts).toOption.map Prod.fst) (Measurable.of_discrete)

noncomputable def successLaw (p : Program α) : Probability (Option α) :=
  Probability.ofProgram (p.map some)

/-- A quantitative generator contract transfers any ideal event bound to
successful executions. The error parameter also accounts for exhausted draws. -/
theorem execution_bound [DiscreteMeasurableSpace α] (p : Program α)
    (seed : Probability Generator) (attempts : Nat) (δ B : ENNReal)
    (h : LawEnvelope (p.executionLaw seed attempts) p.successLaw δ) (s : Set α)
    (hb : p.law.toMeasure s ≤ B) :
    (p.executionLaw seed attempts).measure (some '' s) ≤ B + δ := by
  have he := h.event_bound (some '' s) (by stoch_measurability)
  have hm : p.successLaw.measure (some '' s) = p.law.toMeasure s := by
    change (p.map some).law.toMeasure (some '' s) = _
    rw [law_map, ← PMF.toMeasure_map some p.law (by stoch_measurability),
      Measure.map_apply (by stoch_measurability) (by stoch_measurability)]
    congr 1
    exact Set.preimage_image_eq _ (Option.some_injective α)
  rw [hm] at he
  exact he.trans (by simpa only [add_comm] using add_le_add_right hb δ)

end Program
end Stochastic
