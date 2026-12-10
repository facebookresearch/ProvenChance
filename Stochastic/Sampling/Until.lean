-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Init.Internal.Order.MonadTail

@[expose] public section
namespace Stochastic.Until
open scoped Lean.Order Lean.Order.MonadTail

/-- Execute a state transition until it returns a result. The kernel-visible
least fixed point has an unfolding equation; it is not an opaque recursive
implementation. Entropy acquisition and its errors remain in the given monad. -/
def run {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    {σ α : Type} [Nonempty α] (step : σ → m (α ⊕ σ)) (state : σ) : m α := do
  match ← step state with
  | .inl output => return output
  | .inr next => run step next
partial_fixpoint

theorem run_done {m : Type → Type} [Monad m] [LawfulMonad m] [Lean.Order.MonadTail m]
    {σ α : Type} [Nonempty α] (step : σ → m (α ⊕ σ)) (state : σ) (output : α)
    (h : step state = pure (.inl output)) : run step state = pure output := by
  rw [run.eq_def,h,pure_bind]

theorem run_continue {m : Type → Type} [Monad m] [LawfulMonad m] [Lean.Order.MonadTail m]
    {σ α : Type} [Nonempty α] (step : σ → m (α ⊕ σ)) (state next : σ)
    (h : step state = pure (.inr next)) : run step state = run step next := by
  rw [run.eq_def,h,pure_bind]

/-- An explicit budget never reads a transition after it is exhausted. -/
def runBudget {m : Type → Type} [Monad m] {σ α : Type} (step : σ → m (α ⊕ σ)) :
    Nat → σ → m (Option α)
  | 0,_ => pure none
  | fuel+1,state => do
    match ← step state with
    | .inl output => return some output
    | .inr next => runBudget step fuel next

theorem runBudget_zero {m : Type → Type} [Monad m] {σ α : Type}
    (step : σ → m (α ⊕ σ)) (state : σ) : runBudget step 0 state = pure none := rfl

end Stochastic.Until
