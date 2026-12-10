-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Until

@[expose] public section
namespace Stochastic.Until
open scoped Lean.Order Lean.Order.MonadTail

/-- Every finite accepted run agrees with the unbounded least fixed point. -/
theorem runBudget_some {σ α : Type} [Nonempty α] (step : σ → Option (α ⊕ σ))
    (fuel : Nat) (state : σ) (output : α) (h : runBudget step fuel state = some output) :
    run step state = some output := by
  induction fuel generalizing state with
  | zero => cases h
  | succ fuel ih =>
    cases hs : step state with
    | none => simp [runBudget,hs] at h
    | some choice =>
      cases choice with
      | inl result =>
        have he : result = output := by simpa [runBudget,hs] using h
        subst result
        rw [run.eq_def,hs]
        rfl
      | inr next =>
        have hn : runBudget step fuel next = some output := by simpa [runBudget,hs] using h
        rw [run.eq_def,hs]
        exact ih next hn

/-- A result of the unbounded runner has a finite accepting execution.
The proof uses the admissible induction principle of Lean's least fixed point. -/
theorem run_some_has_budget {σ α : Type} [Nonempty α] (step : σ → Option (α ⊕ σ)) :
    ∀ state output, run step state = some output → ∃ fuel, runBudget step fuel state = some output := by
  apply run.fixpoint_induct step
    (motive := fun rec => ∀ state output, rec state = some output →
      ∃ fuel, runBudget step fuel state = some output)
  · exact Lean.Order.admissible_pi_apply _ (fun state =>
      Lean.Order.admissible_pi _ (fun output => Lean.Order.Option.admissible_eq_some _ output))
  · intro rec ih state output h
    cases hs : step state with
    | none => simp [hs] at h
    | some choice =>
      cases choice with
      | inl result =>
        have he : result = output := by simpa [hs] using h
        subst result
        exact ⟨1,by simp [runBudget,hs]⟩
      | inr next =>
        have hn : rec next = some output := by simpa [hs] using h
        obtain ⟨fuel,hfuel⟩ := ih next output hn
        exact ⟨fuel+1,by simpa [runBudget,hs] using hfuel⟩

theorem run_some_iff_budget {σ α : Type} [Nonempty α] (step : σ → Option (α ⊕ σ))
    (state : σ) (output : α) :
    run step state = some output ↔ ∃ fuel, runBudget step fuel state = some output :=
  ⟨run_some_has_budget step state output,fun ⟨fuel,h⟩ => runBudget_some step fuel state output h⟩

end Stochastic.Until
