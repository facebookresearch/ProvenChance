-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Coupling
public import Stochastic.Optional
@[expose] public section
namespace Stochastic.PartialRoundLaw
open MeasureTheory Set
open scoped ENNReal
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [DiscreteMeasurableSpace β]

def accepted (s : Set β) : Set (Option β) := {value | ∃ b ∈ s, value = some b}

/-- Successful outputs have the exact rounded target, without conditioning. -/
theorem accepted_dominated {p : Probability α} {q : Probability (Option β)}
    (c : Coupling p q) (rounded : α → β) (hr : Measurable rounded)
    (hsound : ∀ᵐ xy ∂c.joint.measure, ∀ b, xy.2 = some b → rounded xy.1 = b)
    (s : Set β) : q.measure (accepted s) ≤ p.measure (rounded ⁻¹' s) := by
  rw [← c.snd, Measure.map_apply measurable_snd (MeasurableSet.of_discrete),
    ← c.fst, Measure.map_apply measurable_fst ((MeasurableSet.of_discrete).preimage hr)]
  apply measure_mono_ae
  filter_upwards [hsound] with xy hxy
  rintro ⟨b,hb,he⟩
  change rounded xy.1 ∈ s
  rw [hxy b he]
  exact hb

/-- All missing target mass is charged to explicit unsuccessful output. -/
theorem target_le_accepted_add_failure {p : Probability α} {q : Probability (Option β)}
    (c : Coupling p q) (rounded : α → β) (hr : Measurable rounded)
    (hsound : ∀ᵐ xy ∂c.joint.measure, ∀ b, xy.2 = some b → rounded xy.1 = b)
    (s : Set β) : p.measure (rounded ⁻¹' s) ≤ q.measure (accepted s)+q.measure {none} := by
  rw [← c.fst, Measure.map_apply measurable_fst ((MeasurableSet.of_discrete).preimage hr),
    ← c.snd, Measure.map_apply measurable_snd (MeasurableSet.of_discrete),
    Measure.map_apply measurable_snd (MeasurableSet.of_discrete)]
  apply le_trans (b := c.joint.measure
    (Prod.snd ⁻¹' accepted s ∪ Prod.snd ⁻¹' ({none} : Set (Option β)))) ?_
    (measure_union_le _ _)
  apply measure_mono_ae
  filter_upwards [hsound] with xy hxy
  intro hs
  cases he : xy.2 with
  | none => exact Or.inr he
  | some b =>
    apply Or.inl
    refine ⟨b,?_,he⟩
    change rounded xy.1 ∈ s at hs
    simpa only [hxy b he] using hs

end Stochastic.PartialRoundLaw
