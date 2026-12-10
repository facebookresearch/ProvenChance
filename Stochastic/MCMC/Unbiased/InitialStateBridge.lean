-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.SampleEquation
public import Stochastic.MCMC.Unbiased.FiniteEstimate
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory

/-- An admitted initial pair comes from the actual successful three-draw
history, never from a default or substituted initial state. -/
theorem initial_history_of_pair {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (pair : Fin N × Fin N) (accepted : initialState plan bits=some pair) :
    ∃ x0 : Fin N, (Initialization.trajectory plan 3 bits).1=some [pair.1,pair.2,x0] := by
  cases historyEq : (Initialization.trajectory plan 3 bits).1 with
  | none => simp only [initialState,historyEq,Initialization.pair] at accepted; cases accepted
  | some history =>
    cases history with
    | nil => simp only [initialState,historyEq,Initialization.pair] at accepted; cases accepted
    | cons x1 rest =>
      cases rest with
      | nil => simp only [initialState,historyEq,Initialization.pair] at accepted; cases accepted
      | cons y0 rest =>
        cases rest with
        | nil => simp only [initialState,historyEq,Initialization.pair] at accepted; cases accepted
        | cons x0 rest =>
          cases rest with
          | nil =>
            have pairEq : (x1,y0)=pair := by simpa only [initialState,historyEq,Initialization.pair,Option.some.injEq] using accepted
            rw [← pairEq]
            exact ⟨x0,rfl⟩
          | cons next rest => simp only [initialState,historyEq,Initialization.pair] at accepted; cases accepted

/-- The successful native initialization has the exact rational accumulator
and time used in the adaptive trajectory proof. -/
theorem initial_state_eq {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) (x0 y0 x1 : Fin N)
    (history : (Initialization.trajectory plan 3 bits).1=some [x1,y0,x0]) :
    initialCorrectionState plan (x0,y0,x1)=⟨(x1,y0),partialQQ plan bits 0,1⟩ := by
  have pairState : (trajectory plan 0 bits).1=some (x1,y0) := by
    change Initialization.pair (Initialization.trajectory plan 3 bits).1=_
    rw [history]
    rfl
  have first : firstState plan bits=some x0 := by
    change Initialization.first (Initialization.trajectory plan 3 bits).1=_
    rw [history]
    rfl
  simp only [initialCorrectionState,partialQQ,initialQQ,first,correctionQQ,pairState]
  congr 1
  ring

end Stochastic.FiniteCoupling.LaggedTrajectory
