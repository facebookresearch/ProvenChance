-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.UntilCorrectness

@[expose] public section
namespace Stochastic.Until
open scoped Lean.Order Lean.Order.MonadTail

/-- Finite accepted executions preserve both the result and the final source state. -/
theorem runBudget_stateT_some {σ θ α : Type} [Nonempty α]
    (step : σ → StateT θ Option (α ⊕ σ)) (fuel : Nat) (state : σ) (source : θ)
    (output : α) (finalSource : θ)
    (h : runBudget (m := StateT θ Option) step fuel state source = some (some output,finalSource)) :
    run (m := StateT θ Option) step state source = some (output,finalSource) := by
  induction fuel generalizing state source with
  | zero => cases h
  | succ fuel ih =>
    rw [runBudget] at h
    change (step state source).bind (fun (result,nextSource) => (match result with
      | .inl value => (pure (some value) : StateT θ Option (Option α))
      | .inr next => runBudget (m := StateT θ Option) step fuel next) nextSource) = some (some output,finalSource) at h
    cases hs : step state source with
    | none => rw [hs,Option.bind_none] at h; cases h
    | some result =>
      rcases result with ⟨choice,nextSource⟩
      cases choice with
      | inl result =>
        rw [hs,Option.bind_some] at h
        change some (some result,nextSource) = some (some output,finalSource) at h
        have he : (result,nextSource) = (output,finalSource) := by
          simpa only [Option.some.injEq,Prod.mk.injEq] using h
        rw [run.eq_def]
        change (step state source).bind _ = _
        rw [hs,Option.bind_some]
        change some (result,nextSource) = some (output,finalSource)
        exact congrArg some he
      | inr next =>
        have hn : runBudget (m := StateT θ Option) step fuel next nextSource = some (some output,finalSource) := by
          simpa only [hs,Option.bind_some] using h
        rw [run.eq_def]
        change (step state source).bind _ = _
        simpa only [hs,Option.bind_some] using ih next nextSource hn

/-- No extra result can appear at the least fixed point of a stateful source. -/
theorem run_stateT_some_has_budget {σ θ α : Type} [Nonempty α]
    (step : σ → StateT θ Option (α ⊕ σ)) :
    ∀ state source output, run (m := StateT θ Option) step state source = some output →
      ∃ fuel, runBudget (m := StateT θ Option) step fuel state source = some (some output.1,output.2) := by
  apply run.fixpoint_induct (m := StateT θ Option) step
    (motive := fun rec => ∀ state source output, rec state source = some output →
      ∃ fuel, runBudget (m := StateT θ Option) step fuel state source = some (some output.1,output.2))
  · exact Lean.Order.admissible_pi_apply _ (fun state =>
      Lean.Order.admissible_pi_apply _ (fun source =>
        Lean.Order.admissible_pi _ (fun output => Lean.Order.Option.admissible_eq_some _ output)))
  · intro rec ih state source output h
    change (step state source).bind (fun (result,nextSource) => (match result with
      | .inl value => (pure value : StateT θ Option α)
      | .inr next => rec next) nextSource) = some output at h
    cases hs : step state source with
    | none => rw [hs,Option.bind_none] at h; cases h
    | some result =>
      rcases result with ⟨choice,nextSource⟩
      cases choice with
      | inl result =>
        rw [hs,Option.bind_some] at h
        change some (result,nextSource) = some output at h
        have he : (result,nextSource) = output := Option.some.inj h
        refine ⟨1,?_⟩
        rw [runBudget]
        change (step state source).bind _ = _
        rw [hs,Option.bind_some]
        cases he
        rfl
      | inr next =>
        have hn : rec next nextSource = some output := by simpa only [hs,Option.bind_some] using h
        obtain ⟨fuel,hfuel⟩ := ih next nextSource output hn
        refine ⟨fuel+1,?_⟩
        rw [runBudget]
        change (step state source).bind _ = _
        rw [hs,Option.bind_some]
        exact hfuel

theorem run_stateT_some_iff_budget {σ θ α : Type} [Nonempty α]
    (step : σ → StateT θ Option (α ⊕ σ)) (state : σ) (source : θ) (output : α × θ) :
    run (m := StateT θ Option) step state source = some output ↔
      ∃ fuel, runBudget (m := StateT θ Option) step fuel state source = some (some output.1,output.2) :=
  ⟨run_stateT_some_has_budget step state source output,
    fun ⟨fuel,h⟩ => runBudget_stateT_some step fuel state source output.1 output.2 h⟩

end Stochastic.Until
