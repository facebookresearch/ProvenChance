-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.UntilStateT
public import Stochastic.Sampling.BitBind
public import Stochastic.Randomness.LawApproxBind
@[expose] public section

namespace Stochastic.CFTP

/-- A coupled transition stores the image of every state. The same map is
used for every initial state in the backward construction. -/
structure StateMap (N : Nat) where
  images : Vector (Fin N) N
  deriving DecidableEq

def StateMap.apply {N : Nat} (map : StateMap N) (state : Fin N) : Fin N := map.images[state.val]

def StateMap.identity (N : Nat) : StateMap N := ⟨Vector.ofFn id⟩

/-- An older transition is composed on the right. Reversing this order would
change coupling from the past into an ordinary forward trajectory. -/
def StateMap.prepend {N : Nat} (recent older : StateMap N) : StateMap N :=
  ⟨Vector.ofFn (fun i => recent.apply (older.apply i))⟩

theorem StateMap.apply_identity {N : Nat} (state : Fin N) :
    (StateMap.identity N).apply state = state := by
  simp only [StateMap.identity,StateMap.apply,Vector.getElem_ofFn]
  rfl

theorem StateMap.apply_prepend {N : Nat} (recent older : StateMap N) (state : Fin N) :
    (recent.prepend older).apply state = recent.apply (older.apply state) := by
  simp only [StateMap.prepend,StateMap.apply,Vector.getElem_ofFn]

/-- Coalescence is checked over all states, with a proved nonempty state
space. No arbitrary state is substituted for an empty state space. -/
def StateMap.collapse {N : Nat} (positive : 0 < N) (map : StateMap N) : Option (Fin N) :=
  let root : Fin N := ⟨0,positive⟩
  if ∀ state, map.apply state = map.apply root then some (map.apply root) else none

theorem StateMap.collapse_some {N : Nat} (positive : 0 < N) (map : StateMap N)
    (output : Fin N) :
    map.collapse positive = some output ↔ ∀ state, map.apply state = output := by
  unfold StateMap.collapse
  dsimp only
  split_ifs with h
  · constructor
    · intro he
      have hr := Option.some.inj he
      intro state
      exact (h state).trans hr
    · intro he
      exact congrArg some (he ⟨0,positive⟩)
  · constructor
    · intro he
      cases he
    · intro he
      exact False.elim (h (fun state => (he state).trans (he ⟨0,positive⟩).symm))

theorem StateMap.coalescence_preserved {N : Nat} (positive : 0 < N)
    (recent older : StateMap N) (output : Fin N)
    (h : recent.collapse positive = some output) :
    (recent.prepend older).collapse positive = some output := by
  apply (StateMap.collapse_some positive _ output).mpr
  intro state
  rw [StateMap.apply_prepend]
  exact (StateMap.collapse_some positive recent output).mp h (older.apply state)

/-- Input maps are supplied from time -1 backwards. The cached composition is
updated without discarding any map that has already been sampled. -/
def composeHistory {N : Nat} : List (StateMap N) → StateMap N
  | [] => StateMap.identity N
  | recent :: older => recent.prepend (composeHistory older)

theorem composeHistory_cons {N : Nat} (recent : StateMap N) (older : List (StateMap N))
    (state : Fin N) :
    (composeHistory (recent :: older)).apply state = recent.apply ((composeHistory older).apply state) :=
  StateMap.apply_prepend _ _ _

theorem composeHistory_append {N : Nat} (recent older : List (StateMap N))
    (state : Fin N) :
    (composeHistory (recent ++ older)).apply state =
      (composeHistory recent).apply ((composeHistory older).apply state) := by
  induction recent generalizing state with
  | nil => simp only [List.nil_append,composeHistory,StateMap.apply_identity]
  | cons head tail ih =>
    simp only [List.cons_append,composeHistory_cons,ih]

theorem history_coalescence_preserved {N : Nat} (positive : 0 < N)
    (recent older : List (StateMap N)) (output : Fin N)
    (h : (composeHistory recent).collapse positive = some output) :
    (composeHistory (recent ++ older)).collapse positive = some output := by
  apply (StateMap.collapse_some positive _ output).mpr
  intro state
  rw [composeHistory_append]
  exact (StateMap.collapse_some positive _ output).mp h ((composeHistory older).apply state)

/-- The unbounded runner uses Lean's kernel-visible least fixed point. Every
accepted result has a finite execution retaining its final source state. -/
def step {m : Type → Type} [Monad m] {N : Nat} (positive : 0 < N)
    (draw : m (StateMap N)) (recent : StateMap N) : m (Fin N ⊕ StateMap N) := do
  let older ← draw
  let next := recent.prepend older
  match next.collapse positive with
  | some output => return .inl output
  | none => return .inr next

def runBudget {m : Type → Type} [Monad m] {N : Nat} (positive : 0 < N)
    (draw : m (StateMap N)) (budget : Nat) : m (Option (Fin N)) :=
  Until.runBudget (step positive draw) budget (StateMap.identity N)

theorem runBudget_zero {m : Type → Type} [Monad m] {N : Nat} (positive : 0 < N)
    (draw : m (StateMap N)) : runBudget positive draw 0 = pure none := rfl

end Stochastic.CFTP
