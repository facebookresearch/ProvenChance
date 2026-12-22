-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.GeneralBitLaw
public import Mathlib.Order.Hom.Basic
@[expose] public section

namespace Stochastic.CFTP.Monotone

/-- Backward composition of monotone transitions. The oldest map is on the
right, exactly as in the state-table CFTP interpreter. -/
def compose {α : Type*} [Preorder α] {L : Nat} (updates : Fin L → α →o α) :
    (n : Nat) → (Fin n → Fin L) → α →o α
  | 0, _ => OrderHom.id
  | n + 1, source => (updates (source 0)).comp (compose updates n (Fin.tail source))

/-- Only the bottom and top configurations are evaluated. Deciding equality
of two n-site configurations inspects n sites, not all 2^n configurations. -/
def sandwich {α : Type*} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {L : Nat} (updates : Fin L → α →o α) (n : Nat) (source : Fin n → Fin L) : Option α :=
  if n = 0 then none else
    let f := compose updates n source
    if f ⊥ = f ⊤ then some (f ⊥) else none

theorem endpoints_constant {α : Type*} [PartialOrder α] [BoundedOrder α]
    (f : α →o α) (equal : f ⊥ = f ⊤) (state : α) : f state = f ⊥ := by
  apply le_antisymm
  · rw [equal]
    exact f.monotone le_top
  · exact f.monotone bot_le

/-- Endpoint equality is equivalent to genuine coalescence of every initial
configuration; this is not a heuristic stopping criterion. -/
theorem sandwich_some {α : Type*} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {L : Nat} (updates : Fin L → α →o α) (n : Nat) (source : Fin n → Fin L) (output : α) :
    sandwich updates n source = some output ↔
      n ≠ 0 ∧ ∀ state, compose updates n source state = output := by
  unfold sandwich
  split_ifs with empty
  · constructor
    · intro impossible; cases impossible
    · rintro ⟨nonempty, _⟩; exact False.elim (nonempty empty)
  · dsimp only
    split_ifs with equal
    · constructor
      · intro accepted
        have root := Option.some.inj accepted
        exact ⟨empty, fun state => (endpoints_constant _ equal state).trans root⟩
      · rintro ⟨_, constant⟩
        exact congrArg some (constant ⊥)
    · constructor
      · intro impossible; cases impossible
      · rintro ⟨_, constant⟩
        exact False.elim (equal ((constant ⊥).trans (constant ⊤).symm))

/-- Encoding is used only to prove correspondence with the existing finite
state semantics. The sandwich function itself never constructs this table. -/
def encode {α : Type*} [Preorder α] {N : Nat} (e : α ≃ Fin N) (update : α →o α) : StateMap N :=
  ⟨Vector.ofFn (fun state => e (update (e.symm state)))⟩

theorem encode_apply {α : Type*} [Preorder α] {N : Nat}
    (e : α ≃ Fin N) (update : α →o α) (state : α) :
    (encode e update).apply (e state) = e (update state) := by
  simp [encode, StateMap.apply]

theorem compose_encode_apply {α : Type*} [Preorder α] {N L : Nat}
    (e : α ≃ Fin N) (updates : Fin L → α →o α) (n : Nat)
    (source : Fin n → Fin L) (state : α) :
    (composePrefix (fun choice => encode e (updates choice)) n source).apply (e state) =
      e (compose updates n source state) := by
  induction n generalizing state with
  | zero => exact StateMap.apply_identity _
  | succ n ih =>
      rw [composePrefix, StateMap.apply_prepend, ih, encode_apply]
      rfl

/-- The efficient endpoint check agrees with the full state-table check for
every finite source, including the explicit failure output. -/
theorem finiteOutput_sandwich {α : Type*} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {N L : Nat} (positive : 0 < N) (e : α ≃ Fin N) (updates : Fin L → α →o α)
    (n : Nat) (source : Fin n → Fin L) :
    finiteOutput positive (fun choice => encode e (updates choice)) n source =
      (sandwich updates n source).map e := by
  cases n with
  | zero => rfl
  | succ n =>
      let f := compose updates (n + 1) source
      change (composePrefix (fun choice => encode e (updates choice)) (n + 1) source).collapse positive = _
      unfold sandwich
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      dsimp only
      split_ifs with equal
      · rw [Option.map_some]
        apply (StateMap.collapse_some positive _ _).mpr
        intro state
        have encoded := compose_encode_apply e updates (n + 1) source (e.symm state)
        rw [e.apply_symm_apply] at encoded
        exact encoded.trans (congrArg e (endpoints_constant f equal (e.symm state)))
      · change _ = none
        cases collapsed :
            (composePrefix (fun choice => encode e (updates choice)) (n + 1) source).collapse positive with
        | none => rfl
        | some output =>
            have constant := (StateMap.collapse_some positive _ output).mp collapsed
            have bottom := (compose_encode_apply e updates (n + 1) source ⊥).symm.trans (constant (e ⊥))
            have top := (compose_encode_apply e updates (n + 1) source ⊤).symm.trans (constant (e ⊤))
            exact False.elim (equal (e.injective (bottom.trans top.symm)))

/-- A native n-site state representation. Its cardinality explains why
endpoint evaluation avoids an exponential state-table construction. -/
abbrev Configuration (n : Nat) := Fin n → Bool

theorem configuration_card (n : Nat) : Fintype.card (Configuration n) = 2^n := by
  simp [Configuration]

end Stochastic.CFTP.Monotone
