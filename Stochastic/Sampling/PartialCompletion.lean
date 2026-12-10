-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.PartialRoundLaw
@[expose] public section
namespace Stochastic.PartialRoundLaw
open MeasureTheory Set
open scoped ENNReal
variable {α β : Type*}

def complete (fallback : β) (value : Option β) : β := value.getD fallback

theorem accepted_subset_completed (fallback : β) (s : Set β) :
    accepted s ⊆ complete fallback ⁻¹' s := by
  rintro value ⟨b,hb,rfl⟩
  exact hb

theorem completed_subset_accepted_union_none (fallback : β) (s : Set β) :
    complete fallback ⁻¹' s ⊆ accepted s ∪ {none} := by
  intro value hv
  cases value with
  | none => exact Or.inr rfl
  | some b => exact Or.inl ⟨b,hv,rfl⟩

variable [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace β]

theorem completed_le_target_add_failure {p : Probability α} {q : Probability (Option β)}
    (c : Coupling p q) (rounded : α → β) (hr : Measurable rounded)
    (hsound : ∀ᵐ xy ∂c.joint.measure, ∀ b, xy.2 = some b → rounded xy.1 = b)
    (fallback : β) (s : Set β) :
    (q.measure.map (complete fallback)) s ≤ p.measure (rounded ⁻¹' s)+q.measure {none} := by
  rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
  calc
    q.measure (complete fallback ⁻¹' s) ≤ q.measure (accepted s ∪ {none}) :=
      measure_mono (completed_subset_accepted_union_none fallback s)
    _ ≤ q.measure (accepted s)+q.measure {none} := measure_union_le _ _
    _ ≤ p.measure (rounded ⁻¹' s)+q.measure {none} :=
      add_le_add (accepted_dominated c rounded hr hsound s) le_rfl

theorem target_le_completed_add_failure {p : Probability α} {q : Probability (Option β)}
    (c : Coupling p q) (rounded : α → β) (hr : Measurable rounded)
    (hsound : ∀ᵐ xy ∂c.joint.measure, ∀ b, xy.2 = some b → rounded xy.1 = b)
    (fallback : β) (s : Set β) :
    p.measure (rounded ⁻¹' s) ≤ (q.measure.map (complete fallback)) s+q.measure {none} := by
  rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
  exact (target_le_accepted_add_failure c rounded hr hsound s).trans
    (add_le_add (measure_mono (accepted_subset_completed fallback s)) le_rfl)

end Stochastic.PartialRoundLaw
