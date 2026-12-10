-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section

namespace Stochastic

universe u
variable {α : Type u}

/-- The usual measurable sum structure for optional results, respecting the
measurable space of the successful values. -/
def optionCode : Option α → α ⊕ Unit
  | none => .inr ()
  | some a => .inl a

theorem optionCode_injective : Function.Injective (optionCode (α := α)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [optionCode]

instance [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.comap optionCode inferInstance

@[fun_prop] theorem measurable_some [MeasurableSpace α] : Measurable (@Option.some α) :=
  measurable_comap_iff.mpr measurable_inl

instance [MeasurableSpace α] [MeasurableSingletonClass α] : MeasurableSingletonClass (Option α) where
  measurableSet_singleton a := by
    refine ⟨{optionCode a}, ?_, ?_⟩
    · change MeasurableSet ((Sum.inl : α → α ⊕ Unit) ⁻¹' {optionCode a}) ∧
        MeasurableSet ((Sum.inr : Unit → α ⊕ Unit) ⁻¹' {optionCode a})
      cases a with
      | none =>
        have he : (Sum.inl : α → α ⊕ Unit) ⁻¹' {Sum.inr ()} = ∅ := by ext x; simp
        rw [optionCode, he]
        exact ⟨MeasurableSet.empty, Subsingleton.measurableSet⟩
      | some a =>
        have he : (Sum.inl : α → α ⊕ Unit) ⁻¹' {Sum.inl a} = {a} := by ext x; simp
        rw [optionCode, he]
        exact ⟨MeasurableSet.singleton a, Subsingleton.measurableSet⟩
    ext x
    simp [optionCode_injective.eq_iff]

instance [MeasurableSpace α] [DiscreteMeasurableSpace α] : DiscreteMeasurableSpace (Option α) where
  forall_measurableSet s := by
    refine ⟨optionCode '' s, ?_, Set.preimage_image_eq _ optionCode_injective⟩
    change MeasurableSet ((Sum.inl : α → α ⊕ Unit) ⁻¹' (optionCode '' s)) ∧
      MeasurableSet ((Sum.inr : Unit → α ⊕ Unit) ⁻¹' (optionCode '' s))
    exact ⟨MeasurableSet.of_discrete, Subsingleton.measurableSet⟩

end Stochastic
