-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.UntilStateT

@[expose] public section
namespace Stochastic.Until

/-- A finite accepted execution of a doubly stateful source certifies the
unbounded driver, preserving both its buffer and reader state. -/
theorem runBudget_stateT2_some {σ θ η α : Type} [Nonempty α]
    (step : σ → StateT θ (StateT η Option) (α ⊕ σ)) (fuel : Nat)
    (state : σ) (source : θ) (reader : η) (output : α) (finalSource : θ) (finalReader : η)
    (h : runBudget step fuel state source reader=some ((some output,finalSource),finalReader)) :
    run step state source reader=some ((output,finalSource),finalReader) := by
  induction fuel generalizing state source reader with
  | zero => cases h
  | succ fuel ih =>
    rw [runBudget] at h
    change (step state source reader).bind (fun ((result,nextSource),nextReader) =>
      (match result with
      | .inl value => (pure (some value) : StateT θ (StateT η Option) (Option α))
      | .inr next => runBudget step fuel next) nextSource nextReader) = _ at h
    cases hs : step state source reader with
    | none => rw [hs,Option.bind_none] at h; cases h
    | some result =>
      rcases result with ⟨⟨choice,nextSource⟩,nextReader⟩
      cases choice with
      | inl result =>
        rw [hs,Option.bind_some] at h
        change some ((some result,nextSource),nextReader)=some ((some output,finalSource),finalReader) at h
        have he : result=output ∧ nextSource=finalSource ∧ nextReader=finalReader := by
          simpa only [Option.some.injEq,Prod.mk.injEq,and_assoc] using h
        rcases he with ⟨rfl,rfl,rfl⟩
        rw [run.eq_def]
        change (step state source reader).bind _ = _
        rw [hs,Option.bind_some]
        rfl
      | inr next =>
        have hn : runBudget step fuel next nextSource nextReader=
            some ((some output,finalSource),finalReader) := by
          simpa only [hs,Option.bind_some] using h
        rw [run.eq_def]
        change (step state source reader).bind _ = _
        simpa only [hs,Option.bind_some] using ih next nextSource nextReader hn

end Stochastic.Until
