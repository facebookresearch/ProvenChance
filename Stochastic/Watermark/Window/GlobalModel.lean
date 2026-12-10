-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Window.GlobalProgram
@[expose] public section
namespace Stochastic.WatermarkWindow

/-- A-priori distinct-query count; it is independent of observed words. -/
theorem globalProgram_within {C : Nat} {Token Word : Type} (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Word → Token)
    (n time : Nat) (limit : time+n≤H) (state : State (Fin C) Token) :
    (globalProgram H window context kernel n time limit state).Within n := by
  intro oracle
  induction n generalizing time state with
  | zero => simp only [globalProgram,OracleProgram.trace,OracleProgram.footprint,List.map_nil,List.toFinset_nil,Finset.card_empty,Nat.le_refl]
  | succ n ih =>
    simp only [globalProgram,OracleProgram.trace,OracleProgram.footprint,List.map_cons,List.toFinset_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih (time+1) _ _))

/-- The model redraws one word independently at every context-conditioned
transition. It has the same update code as the executed reference. -/
noncomputable def modelState {Context Token Word : Type} [DecidableEq Context]
    (window : Nat) (context : List Token → Context) (kernel : List Token → Word → Token)
    (replyLaw : PMF Word) : Nat → State Context Token → PMF (State Context Token)
  | 0,state => PMF.pure state
  | n+1,state => replyLaw.bind (fun word => modelState window context kernel replyLaw n
      (update window context kernel state word))

/-- Retaining or erasing the ideal query trace produces exactly the same
adaptive independent-word model. -/
theorem globalProgram_fresh_model {C : Nat} {Token Word : Type} (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Word → Token) (replyLaw : PMF Word)
    (n time : Nat) (limit : time+n≤H) (state : State (Fin C) Token) :
    (OracleProgram.freshTraceLaw replyLaw (globalProgram H window context kernel n time limit state)).map Prod.snd=
      modelState window context kernel replyLaw n state := by
  induction n generalizing time state with
  | zero => simp only [globalProgram,OracleProgram.freshTraceLaw,PMF.pure_map,modelState]
  | succ n ih =>
    simp only [globalProgram,OracleProgram.freshTraceLaw,PMF.map_bind,PMF.map_comp,Function.comp_def]
    simp only [ih,modelState]

/-- Fresh query addresses are proved from empty initial state before any
source is run; no independence assertion is assumed from an observed path. -/
theorem globalProgram_initial_fresh {C : Nat} {Token Word : Type} (H window : Nat)
    (context : List Token → Fin C) (kernel : List Token → Word → Token) :
    (globalProgram H window context kernel H 0 (by omega) initial).FreshOn ∅ := by
  apply globalProgram_fresh
  intro address absent
  cases absent

end Stochastic.WatermarkWindow
