-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Stochastic.FinVector

@[expose] public section

/-!
# A language for terminating, finitely sampled algorithms

The syntax contains no probability values or generator state. Interpretations
give a program its mathematical law or execute its finite choices.
-/

namespace Stochastic

universe u v w

/-- A return value or a uniform draw from a provably nonempty finite range. -/
inductive Program (α : Type u) where
  | pure (value : α) : Program α
  | draw (bound : Nat) (positive : 0 < bound)
      (next : Fin bound → Program α) : Program α

namespace Program

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Substitute a continuation at every return node. -/
def bind (p : Program α) (f : α → Program β) : Program β :=
  match p with
  | .pure a => f a
  | .draw n hn next => .draw n hn (fun i => bind (next i) f)

/-- Apply a deterministic function to a program's result. -/
def map (f : α → β) (p : Program α) : Program β :=
  p.bind (fun a => .pure (f a))

instance : Monad Program where
  pure := .pure
  bind := bind
  map := map

@[simp] theorem pure_bind (a : α) (f : α → Program β) :
    (Program.pure a).bind f = f a := rfl

@[simp] theorem draw_bind (n : Nat) (hn : 0 < n)
    (next : Fin n → Program α) (f : α → Program β) :
    (Program.draw n hn next).bind f = .draw n hn (fun i => (next i).bind f) := rfl

@[simp] theorem bind_pure (p : Program α) : p.bind Program.pure = p := by
  induction p with
  | pure a => rfl
  | draw n hn next ih =>
      simp only [draw_bind]
      congr 1
      funext i
      exact ih i

theorem bind_assoc (p : Program α) (f : α → Program β) (g : β → Program γ) :
    (p.bind f).bind g = p.bind (fun a => (f a).bind g) := by
  induction p with
  | pure a => rfl
  | draw n hn next ih =>
      simp only [draw_bind]
      congr 1
      funext i
      exact ih i

instance : LawfulMonad Program := LawfulMonad.mk'
  (bind_pure_comp := fun _ _ => rfl)
  (id_map := bind_pure)
  (pure_bind := pure_bind)
  (bind_assoc := bind_assoc)

@[simp] theorem map_pure (f : α → β) (a : α) :
    (Program.pure a).map f = .pure (f a) := rfl

@[simp] theorem map_id (p : Program α) : p.map id = p := bind_pure p

theorem map_bind (p : Program α) (f : α → Program β) (g : β → γ) :
    (p.bind f).map g = p.bind (fun a => (f a).map g) := bind_assoc p f _

@[simp] theorem bind_map (p : Program α) (f : α → β) (g : β → Program γ) :
    (p.map f).bind g = p.bind (fun a => g (f a)) := by
  simp only [map, bind_assoc, pure_bind]

theorem map_comp (p : Program α) (f : α → β) (g : β → γ) :
    (p.map f).map g = p.map (g ∘ f) := by
  simp only [map, bind_assoc, pure_bind, Function.comp_def]

/-- The only primitive sampler. Invalid ranges cannot be constructed. -/
def uniform (n : Nat) (hn : 0 < n) : Program (Fin n) :=
  .draw n hn Program.pure

/-- A fair coin, expressed in terms of the finite sampler. -/
def coin : Program Bool :=
  (uniform 2 (by decide)).map (fun i => i.val == 0)

/-- Keep a draw and its dependent result together, exposing the joint law. -/
def joint (p : Program α) (next : α → Program β) : Program (α × β) :=
  p.bind (fun a => (next a).map (fun b => (a, b)))

/-- Two separate draws; either program may itself contain several samples. -/
def pair (p : Program α) (q : Program β) : Program (α × β) :=
  p.joint (fun _ => q)

/-- A vector of `n` independent executions of the same program. -/
def iid (n : Nat) (p : Program α) : Program (Fin n → α) :=
  match n with
  | 0 => .pure Fin.elim0
  | n + 1 => p.bind (fun a => (iid n p).map (Fin.cons a))

/-- Fold samples in chronological order without materializing a sample vector. -/
def foldSamples {σ : Type v} (n : Nat) (p : Program α)
    (step : σ → α → σ) (initial : σ) : Program σ :=
  match n with
  | 0 => .pure initial
  | n + 1 => p.bind (fun a => foldSamples n p step (step initial a))

/-- A state transformation commuting with the update can be moved through
a streaming fold. This does not assume any algebraic laws for the states. -/
theorem foldSamples_map {σ : Type v} {τ : Type w} (n : Nat) (p : Program α)
    (step : σ → α → σ) (step' : τ → α → τ) (f : σ → τ)
    (hstep : ∀ s a, f (step s a) = step' (f s) a) (initial : σ) :
    (foldSamples n p step initial).map f = foldSamples n p step' (f initial) := by
  induction n generalizing initial with
  | zero => rfl
  | succ n ih =>
      simp only [foldSamples, map_bind]
      congr 1
      funext a
      rw [ih, hstep]

/-- The deterministic fold corresponding to `foldSamples`. -/
def foldValues {σ : Type v} (step : σ → α → σ) :
    (n : Nat) → σ → (Fin n → α) → σ
  | 0, initial, _ => initial
  | n + 1, initial, values =>
      foldValues step n (step initial (values 0)) (fun i => values i.succ)

/-- The efficient streaming program is the same program as folding an IID vector.
No associativity or commutativity of `step` is assumed. -/
theorem foldSamples_eq_map_iid {σ : Type v} (n : Nat) (p : Program α)
    (step : σ → α → σ) (initial : σ) :
    foldSamples n p step initial = (iid n p).map (foldValues step n initial) := by
  induction n generalizing initial with
  | zero => rfl
  | succ n ih =>
      simp only [foldSamples, iid, map_bind]
      congr 1
      funext a
      rw [ih, map_comp]
      rfl

end Program

end Stochastic
