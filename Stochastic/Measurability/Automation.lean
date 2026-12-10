-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
--
-- `solve` and `stoch_measurability_track` are adapted from `funProp`/`main` in
-- Mathlib/Tactic/FunProp/Core.lean and `funPropTac` in Mathlib/Tactic/FunProp/Elab.lean
-- (mathlib4 commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842), which carry this notice:
--
--   Copyright (c) 2024 Tomáš Skřivan. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Tomáš Skřivan
--
-- Modified by Meta Platforms, Inc. and affiliates: recursion is fuel-bounded and
-- uncached, a caller-supplied routine is tried first, a countable-oracle query rule
-- is added, and unproved propositional leaves and side conditions become named goals.
module

public import Mathlib.Tactic.FunProp
public import Stochastic.Measurability.BoundedOracle

@[expose] public section

/-! A proof-producing structural measurability tracker. Known rules create a
proof term; unproved propositional leaves remain named Lean goals. Only
reachable, actionable goals are collected, excluding delayed assignments.
Every goal must be closed before Lean accepts the surrounding declaration. -/

open Lean Meta Elab Tactic
open Mathlib.Meta.FunProp

namespace Stochastic.MeasurabilityAutomation

meta def solve (routine : Expr → MetaM (Option Expr)) (fuel : Nat)
    (target : Expr) : FunPropM (Option Result) := do
  match fuel with
  | 0 => throwError "stochastic measurability exceeded its structural depth limit"
  | fuel + 1 =>
    let target ← instantiateMVars target
    if let some proof ← routine target then return some { proof }
    let recur := solve routine fuel
    let result ← match target with
      | .letE .. => letTelescope target fun xs body => do
          let some r ← recur body | return none
          return some { proof := ← mkLambdaFVars (generalizeNondepLet := false) xs r.proof }
      | .forallE .. => forallTelescope target fun xs body => do
          let some r ← recur body | return none
          return some { proof := ← mkLambdaFVars xs r.proof }
      | .mdata _ body => recur body
      | _ => do
        let some (decl, f) ← getFunProp? target | return none
        increaseSteps
        match ← getFunctionData? f (← getUnfoldPred) with
        | .letE f => letCase decl (target.setArg decl.funArgId f) f recur
        | .lam f => applyPiRule decl (target.setArg decl.funArgId f) recur
        | .data data =>
          let target := target.setArg decl.funArgId (← data.toExpr)
          if data.isIdentityFun then
            if let some r ← applyIdRule decl target recur then return some r
          if data.isConstantFun then
            if let some r ← applyConstRule decl target recur then return some r
          if data.mainArgs.size > 1 then
            if let some r ← tryTheorem? target
                (.decl ``Stochastic.CountableOracle.measurable_query) recur then return some r
          match data.fn with
          | .fvar id =>
            if id == data.mainVar.fvarId! then bvarAppCase decl target data recur
            else
              let thms ← getLocalTheorems decl (.fvar id) data.mainArgs data.args.size
              if thms.isEmpty then return none
              tryTheorems decl target data thms recur
          | .const .. | .proj .. =>
            let some name ← data.getFnConstName? | return none
            let thms ← getDeclTheorems decl name data.mainArgs data.args.size
            let localThms ← getLocalTheorems decl (.decl name) data.mainArgs data.args.size
            tryTheorems decl target data (thms ++ localThms) recur
          | _ => return none
    if let some r := result then return some r
    unless ← isProp target do
      throwError "stochastic measurability could not infer a non-propositional parameter"
    return some { proof := ← mkFreshExprSyntheticOpaqueMVar target `measurability.obligation }

elab "stoch_measurability_track" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← goal.getType
    let routine := Mathlib.Meta.FunProp.tacticToDischarge (← `(tactic| first
      | with_reducible assumption | exact Measurable.of_discrete
      | positivity | omega | norm_num | measurability))
    let discharge := fun target => do
      if let some proof ← routine target then return some proof
      unless ← isProp target do return none
      return some (← mkFreshExprSyntheticOpaqueMVar target `measurability.side_condition)
    let context : Mathlib.Meta.FunProp.Context := { disch := discharge }
    let environment ← getEnv
    let state : Mathlib.Meta.FunProp.State := {
      morTheorems := morTheoremsExt.getState environment
      transitionTheorems := transitionTheoremsExt.getState environment }
    let (result, _) ← (solve routine 128 target context).run state
    let some result := result | throwError "stochastic measurability found no structural rule"
    let proof ← instantiateMVars result.proof
    let obligations ← getMVarsNoDelayed proof
    let mut index := 1
    for obligation in obligations do
      unless ← isProp (← obligation.getType) do
        throwError "stochastic measurability left an uninferred parameter"
      obligation.setTag (Name.str `measurability ("obligation_" ++ toString index))
      index := index + 1
    goal.assign proof
    replaceMainGoal obligations.toList

end Stochastic.MeasurabilityAutomation

