-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.IndexedExecution
@[expose] public section

namespace Stochastic.WatermarkRegistry

/-- A registry is fixed before sampling a key and shared by every document.
Full context equality determines its stable field identifiers. -/
structure Registry (Context : Type*) where
  inputs : List Context
  distinct : inputs.Nodup
  limit : inputs.length ≤ 32768

def prepare {Context : Type*} [DecidableEq Context] (inputs : List Context) : Option (Registry Context) :=
  if h : inputs.length ≤ 32768 then
    some ⟨inputs.dedup,List.nodup_dedup inputs,(List.dedup_sublist inputs).length_le.trans h⟩
  else none

def Registry.index {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    (context : Context) : Nat := registry.inputs.findIdx (fun value => decide (value = context))

def Registry.lookup {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    (context : Context) : Option (Fin BinaryGenerator.cardinal) :=
  if h : registry.index context < registry.inputs.length then
    some ⟨registry.index context,h.trans_le (registry.limit.trans (by decide))⟩
  else none

theorem Registry.lookup_identifies {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    (context : Context) (identifier : Fin BinaryGenerator.cardinal) (h : registry.lookup context = some identifier) :
    ∃ hi : identifier.val < registry.inputs.length, registry.inputs[identifier.val] = context := by
  unfold Registry.lookup at h
  split at h
  · rename_i hi
    have he := Option.some.inj h
    subst identifier
    refine ⟨hi,?_⟩
    have hp := List.findIdx_getElem (xs := registry.inputs) (p := fun value => decide (value = context)) (w := hi)
    exact of_decide_eq_true hp
  · contradiction

/-- Stable identifiers are collision free on all registered full contexts,
including contexts appearing in different documents. -/
theorem Registry.lookup_injective {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    (left right : Context) (identifier : Fin BinaryGenerator.cardinal)
    (hl : registry.lookup left = some identifier) (hr : registry.lookup right = some identifier) : left = right := by
  obtain ⟨il,el⟩ := registry.lookup_identifies left identifier hl
  obtain ⟨ir,er⟩ := registry.lookup_identifies right identifier hr
  exact el.symm.trans er

theorem Registry.lookup_complete {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    (context : Context) (h : context ∈ registry.inputs) :
    ∃ identifier, registry.lookup context = some identifier := by
  have hi : registry.index context < registry.inputs.length :=
    List.findIdx_lt_length_of_exists ⟨context,h,by simp⟩
  unfold Registry.lookup
  rw [dite_eq_left hi]
  exact ⟨_,rfl⟩

/-- Produce document identifiers by exact full-context lookup. Missing contexts
are rejected before the caller can read or use a polynomial key. -/
def Registry.identifiers {Context : Type*} [DecidableEq Context] (registry : Registry Context)
    {n : Nat} (document : WatermarkDetector.Plan Context n) :
    Option (Vector (Fin BinaryGenerator.cardinal) (n+1)) :=
  if h : ∀ i : Fin (n+1), (registry.lookup (document.at i)).isSome then
    some (Vector.ofFn (fun i => (registry.lookup (document.at i)).get (h i)))
  else none

end Stochastic.WatermarkRegistry
