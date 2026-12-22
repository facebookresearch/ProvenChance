-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Monotone
@[expose] public section

namespace Stochastic.CFTP.Monotone

/-- Coalescence is decided by the two bounding configurations. -/
def collapse {α : Type} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    (update : α →o α) : Option α :=
  if update ⊥ = update ⊤ then some (update ⊥) else none

theorem encode_comp {α : Type} [Preorder α] {N : Nat} (e : α ≃ Fin N)
    (recent older : α →o α) :
    encode e (recent.comp older) = (encode e recent).prepend (encode e older) := by
  apply congrArg StateMap.mk
  apply Vector.ext
  intro i bound
  simp [encode, StateMap.apply]

theorem encode_id {α : Type} [Preorder α] {N : Nat} (e : α ≃ Fin N) :
    encode e (OrderHom.id : α →o α) = StateMap.identity N := by
  apply congrArg StateMap.mk
  apply Vector.ext
  intro i bound
  simp

/-- The endpoint stopping test has exactly the full-state stopping result,
including failure. The state table is used only in this proof. -/
theorem collapse_encode {α : Type} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {N : Nat} (positive : 0 < N) (e : α ≃ Fin N) (update : α →o α) :
    (encode e update).collapse positive = (collapse update).map e := by
  unfold collapse
  split_ifs with equal
  · rw [Option.map_some]
    apply (StateMap.collapse_some positive _ _).mpr
    intro state
    have encoded := encode_apply e update (e.symm state)
    rw [e.apply_symm_apply] at encoded
    exact encoded.trans (congrArg e (endpoints_constant update equal (e.symm state)))
  · change _ = none
    cases result : (encode e update).collapse positive with
    | none => rfl
    | some output =>
      have constant := (StateMap.collapse_some positive _ output).mp result
      have bottom := (encode_apply e update ⊥).symm.trans (constant (e ⊥))
      have top := (encode_apply e update ⊤).symm.trans (constant (e ⊤))
      exact False.elim (equal (e.injective (bottom.trans top.symm)))

def bitDraw {α : Type} [Preorder α] {L : Nat} {m : Type → Type}
    [Monad m] [Lean.Order.MonadTail m] (data : CategoricalDigits.Weights L)
    (updates : Fin L → α →o α) (coin : m Bool) : m (α →o α) := do
  let choice ← data.runUnbounded coin
  return updates choice.1

/-- The cached backward composition retains every sampled update. Each
iteration evaluates only its bottom and top configurations. -/
def step {α : Type} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {m : Type → Type} [Monad m] (draw : m (α →o α)) (recent : α →o α) :
    m (α ⊕ (α →o α)) := do
  let older ← draw
  let next := recent.comp older
  match collapse next with
  | some output => return .inl output
  | none => return .inr next

def runUnboundedBits {α : Type} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {L : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (data : CategoricalDigits.Weights L) (updates : Fin L → α →o α) (coin : m Bool) : m α :=
  haveI : Nonempty α := ⟨⊥⟩
  Until.run (step (bitDraw data updates coin)) OrderHom.id

def fromSourceUnbounded {α : Type} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {L : Nat} (mass : Speculative.Mass L) (updates : Fin L → α →o α)
    (reader : USize → IO ByteArray) (buffer : BitProgram.Buffer := {}) :
    IO (α × BitProgram.Buffer) :=
  let data := BitChoices.prepared mass
  runUnboundedBits data updates (BitProgram.systemBit reader) buffer

/-- A native step consumes exactly the same DDG draw and retains its source
position. Encoding never changes the stopping decision or transition order. -/
theorem bit_step_encode {α : Type} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {N L : Nat} (positive : 0 < N) (e : α ≃ Fin N) (data : CategoricalDigits.Weights L)
    (updates : Fin L → α →o α) (bits : Nat → Bool) (recent : α →o α) (position : Nat) :
    CFTP.step positive (CFTP.bitDraw data (fun i => encode e (updates i))
      (BitProgram.streamBit bits)) (encode e recent) position =
    (step (bitDraw data updates (BitProgram.streamBit bits)) recent position).map
      (fun result => (result.1.map e (encode e), result.2)) := by
  unfold CFTP.step CFTP.bitDraw step bitDraw
  simp only [stateT_bind_apply]
  cases draw : data.runUnbounded (BitProgram.streamBit bits) position with
  | none => simp
  | some result =>
    simp only [Option.bind_some, stateT_pure_apply]
    rw [← encode_comp, collapse_encode]
    cases collapse (recent.comp (updates result.1.1)) <;> rfl

/-- Every finite execution, including an exhausted budget, preserves the
output and exact source position under the proof-only state encoding. -/
theorem bit_budget_encode {α : Type} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {N L : Nat} (positive : 0 < N) (e : α ≃ Fin N) (data : CategoricalDigits.Weights L)
    (updates : Fin L → α →o α) (bits : Nat → Bool) (fuel : Nat)
    (recent : α →o α) (position : Nat) :
    Until.runBudget (m := StateT Nat Option)
      (CFTP.step positive (CFTP.bitDraw data (fun i => encode e (updates i))
        (BitProgram.streamBit bits))) fuel (encode e recent) position =
    (Until.runBudget (m := StateT Nat Option)
      (step (bitDraw data updates (BitProgram.streamBit bits))) fuel recent position).map
      (fun result => (result.1.map e, result.2)) := by
  induction fuel generalizing recent position with
  | zero => rfl
  | succ fuel ih =>
    rw [Until.runBudget, Until.runBudget, stateT_bind_apply, stateT_bind_apply,
      bit_step_encode]
    cases next : step (bitDraw data updates (BitProgram.streamBit bits)) recent position with
    | none => simp
    | some result =>
      rcases result with ⟨choice, nextPosition⟩
      cases choice with
      | inl output => simp [stateT_pure_apply]
      | inr older =>
          simpa only [Option.map_some, Option.bind_some, Sum.map_inr] using (ih older nextPosition)

/-- The same correspondence holds at the kernel-visible least fixed point,
on every bit stream. Both divergent executions remain none; the complete
final source position is preserved on every accepted execution. -/
theorem runUnboundedBits_encode {α : Type} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {N L : Nat} (positive : 0 < N) (e : α ≃ Fin N) (data : CategoricalDigits.Weights L)
    (updates : Fin L → α →o α) (bits : Nat → Bool) (position : Nat) :
    CFTP.runUnboundedBits positive data (fun i => encode e (updates i))
      (BitProgram.streamBit bits) position =
    (runUnboundedBits data updates (BitProgram.streamBit bits) position).map
      (fun result => (e result.1, result.2)) := by
  have : Nonempty α := ⟨⊥⟩
  have : Nonempty (Fin N) := ⟨⟨0, positive⟩⟩
  let nativeStep := step (bitDraw data updates (BitProgram.streamBit bits))
  let tableStep := CFTP.step positive (CFTP.bitDraw data (fun i => encode e (updates i))
    (BitProgram.streamBit bits))
  have budget (fuel : Nat) :
      Until.runBudget (m := StateT Nat Option) tableStep fuel (StateMap.identity N) position =
      (Until.runBudget (m := StateT Nat Option) nativeStep fuel OrderHom.id position).map
        (fun result => (result.1.map e, result.2)) := by
    simpa only [encode_id] using
      (bit_budget_encode positive e data updates bits fuel OrderHom.id position)
  have forward (value : α) (finalPosition : Nat)
      (accepted : runUnboundedBits data updates (BitProgram.streamBit bits) position =
        some (value, finalPosition)) :
      CFTP.runUnboundedBits positive data (fun i => encode e (updates i))
        (BitProgram.streamBit bits) position = some (e value, finalPosition) := by
    change Until.run (m := StateT Nat Option) nativeStep OrderHom.id position =
      some (value, finalPosition) at accepted
    obtain ⟨fuel, finite⟩ := Until.run_stateT_some_has_budget nativeStep OrderHom.id
      position (value, finalPosition) accepted
    have encoded := budget fuel
    rw [finite, Option.map_some, Option.map_some] at encoded
    exact Until.runBudget_stateT_some tableStep fuel (StateMap.identity N)
      position (e value) finalPosition encoded
  have backward (value : Fin N) (finalPosition : Nat)
      (accepted : CFTP.runUnboundedBits positive data (fun i => encode e (updates i))
        (BitProgram.streamBit bits) position = some (value, finalPosition)) :
      ∃ output, runUnboundedBits data updates (BitProgram.streamBit bits) position =
        some (output, finalPosition) ∧ e output = value := by
    change Until.run (m := StateT Nat Option) tableStep (StateMap.identity N) position =
      some (value, finalPosition) at accepted
    obtain ⟨fuel, finite⟩ := Until.run_stateT_some_has_budget tableStep (StateMap.identity N)
      position (value, finalPosition) accepted
    have encoded := (budget fuel).symm.trans finite
    obtain ⟨result, executed, represented⟩ := Option.map_eq_some_iff.mp encoded
    have representedOutput := congrArg Prod.fst represented
    obtain ⟨output, returned, code⟩ := Option.map_eq_some_iff.mp representedOutput
    have sourcePosition := congrArg Prod.snd represented
    have nativeBudget : Until.runBudget (m := StateT Nat Option) nativeStep fuel
        OrderHom.id position = some (some output, finalPosition) :=
      executed.trans (congrArg some (Prod.ext returned sourcePosition))
    exact ⟨output, Until.runBudget_stateT_some nativeStep fuel OrderHom.id
      position output finalPosition nativeBudget, code⟩
  cases native : runUnboundedBits data updates (BitProgram.streamBit bits) position with
  | none =>
    cases table : CFTP.runUnboundedBits positive data (fun i => encode e (updates i))
        (BitProgram.streamBit bits) position with
    | none => rfl
    | some result =>
      obtain ⟨output, accepted, _⟩ := backward result.1 result.2 table
      rw [native] at accepted
      cases accepted
  | some result => exact forward result.1 result.2 native

def unboundedBitOutput {α : Type} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {L : Nat} (mass : Speculative.Mass L) (updates : Fin L → α →o α)
    (bits : Nat → Bool) : Option α :=
  (runUnboundedBits (BitChoices.prepared mass) updates (BitProgram.streamBit bits) 0).map Prod.fst

theorem unboundedBitOutput_encode {α : Type} [PartialOrder α] [BoundedOrder α] [DecidableEq α]
    {N L : Nat} (positive : 0 < N) (e : α ≃ Fin N) (mass : Speculative.Mass L)
    (updates : Fin L → α →o α) (bits : Nat → Bool) :
    (unboundedBitOutput mass updates bits).map e =
      CFTP.unboundedBitOutput positive mass (fun i => encode e (updates i)) bits := by
  unfold unboundedBitOutput CFTP.unboundedBitOutput
  rw [runUnboundedBits_encode]
  simp only [Option.map_map, Function.comp_def]

/-- Stationarity is a conclusion about the actual monotone fair-bit runner.
Encoding is bijective and is absent from execution. The only chain hypothesis
is almost-sure coalescence of the backward maps, rather than a supplied π. -/
theorem unboundedBitOutput_stationary_law {α : Type}
    [PartialOrder α] [BoundedOrder α] [DecidableEq α] {N L : Nat}
    (positive : 0 < N) (e : α ≃ Fin N) (mass : Speculative.Mass L)
    (updates : Fin L → α →o α)
    (coalescence : AlmostSureCoalescence positive (fun i => encode e (updates i)) mass.pmf) :
    FairBitStream.measure.map (fun bits => (unboundedBitOutput mass updates bits).map e) =
      ((coalescedLaw positive (fun i => encode e (updates i)) mass.pmf coalescence).map some).toMeasure := by
  simp_rw [unboundedBitOutput_encode positive e]
  exact generalBitOutput_stationary_law positive mass _ coalescence

end Stochastic.CFTP.Monotone
