-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Detector
@[expose] public section

namespace Stochastic.WatermarkDetector

/-- Monadic key replies are materialized in the checked distinct-context order.
The erased plan fixes both the query budget and the finite output shape. -/
def Plan.queryM {Context : Type*} {n : Nat} (plan : Plan Context n)
    {m : Type → Type*} [Monad m] (key : Context → m WatermarkScore.Word) : m Float := do
  let replies ← Vector.ofFnM (fun i => key (plan.at i))
  pure (WatermarkBoundedKernel.native plan.pvaluePlan (fun i : Fin (n+1) => replies[i.val]))

theorem Plan.queryM_pure {Context : Type*} {n : Nat} (plan : Plan Context n)
    {m : Type → Type*} [Monad m] [LawfulMonad m] (key : Context → WatermarkScore.Word) :
    plan.queryM (fun context => (pure (key context) : m WatermarkScore.Word)) = pure (plan.executed key) := by
  rw [plan.executed_correct]
  simp only [Plan.queryM,Vector.ofFnM_pure,pure_bind]
  apply congrArg (pure : Float → m Float)
  apply congrArg (WatermarkBoundedKernel.native plan.pvaluePlan)
  funext i
  simp only [Vector.getElem_ofFn,Plan.words]

def evaluateKeyIO {Context : Type*} [DecidableEq Context] (inputs : List Context)
    (key : Context → IO WatermarkScore.Word) : IO (Option Float) := do
  match prepare inputs with
  | none => return none
  | some pair => return some (← pair.2.queryM key)

end Stochastic.WatermarkDetector
