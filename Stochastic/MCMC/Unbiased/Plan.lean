-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.ChainLaw
public import Stochastic.MCMC.Unbiased.Algebra
public import Stochastic.Sampling.Until
@[expose] public section
namespace Stochastic.FiniteCoupling
open scoped BigOperators

/-- A finite lagged-chain estimator with exact rational rewards. Cache bounds
are checked before the N^4 coupled categorical table is allocated. -/
structure UnbiasedPlan (N : Nat) where
  stationary : StationaryPathPlan N
  initial : Speculative.Mass N
  reward : Vector ℚ N
  states_limit : N≤32
  coupling_work_limit : N*N*N*N≤1048576

def UnbiasedPlan.prepare {N : Nat} (chain : StationaryPathPlan N) (initial reward : Vector ℚ N) :
    Option (UnbiasedPlan N) :=
  if profile : N≤32 ∧ N*N*N*N≤1048576 then
    if admitted : (∀ a : Fin N, 0 ≤ initial[a.val]) ∧ (∑ a : Fin N, initial[a.val])=1 then
      some ⟨chain,⟨initial,admitted.1,admitted.2⟩,reward,profile.1,profile.2⟩
    else none
  else none

structure CorrectionState (N : Nat) where
  pair : Fin N × Fin N
  estimate : ℚ
  time : Nat

/-- The loop checks meeting before the next draw. Every correction uses the
new left state and its lagged right state, and zero correction follows meeting. -/
def correctionStep {N : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (reward : Vector ℚ N) (couplings : Vector (CategoricalDigits.Weights (N*N)) (N*N)) (coin : m Bool)
    (state : CorrectionState N) : m (Sum (ℚ × Nat) (CorrectionState N)) := do
  if state.pair.1=state.pair.2 then
    return .inl (state.estimate,state.time)
  else
    let choice ← (couplings[(pairEquiv N N state.pair).val]).runUnbounded coin
    let next := (pairEquiv N N).symm choice.1
    return .inr ⟨next,state.estimate+reward[next.1.val]-reward[next.2.val],state.time+1⟩

/-- One unbounded generic program draws the two initial states, advances the
left chain once, then applies its checked pair coupling until meeting.
The same term is instantiated with deterministic stream bits and buffered IO. -/
def UnbiasedPlan.sample {N : Nat} {m : Type → Type} [Monad m] [Lean.Order.MonadTail m]
    (plan : UnbiasedPlan N) (coin : m Bool) : m (ℚ × Nat) := do
  let initial := plan.initial.rationalWeights.cachedNormalized
  let rows := Vector.ofFn (fun a : Fin N => (plan.stationary.chain.rows a).rationalWeights.cachedNormalized)
  let couplings := Vector.ofFn (fun i : Fin (N*N) =>
    let pair := (pairEquiv N N).symm i
    (plan.stationary.chain.coupling pair.1 pair.2).mass.rationalWeights.cachedNormalized)
  let x0 ← initial.runUnbounded coin
  let y0 ← initial.runUnbounded coin
  let x1 ← (rows[x0.1.val]).runUnbounded coin
  let state : CorrectionState N := ⟨(x1.1,y0.1),
    plan.reward[x0.1.val]+plan.reward[x1.1.val]-plan.reward[y0.1.val],1⟩
  Until.run (correctionStep plan.reward couplings coin) state

def UnbiasedPlan.fromSource {N : Nat} (plan : UnbiasedPlan N) (reader : USize → IO ByteArray)
    (buffer : BitProgram.Buffer := {}) : IO ((ℚ × Nat) × BitProgram.Buffer) :=
  plan.sample (BitProgram.systemBit reader) buffer

/-- Invalid initial laws and resource profiles are rejected before the
unbounded entropy reader is entered. -/
def unbiasedFromCheckedSource {N : Nat} (rows metric : Vector (Vector ℚ N) N) (rate : ℚ)
    (edges : List (RawEdge N)) (steps : Vector (Vector (List Nat) N) N)
    (target initial reward : Vector ℚ N) (reader : USize → IO ByteArray) (buffer : BitProgram.Buffer := {}) :
    IO (Option ((ℚ × Nat) × BitProgram.Buffer)) := do
  if N>32 ∨ N*N*N*N>1048576 then return none
  else
    match PathPlan.prepareData rows metric rate edges steps with
    | none => return none
    | some chain =>
      match StationaryPathPlan.prepare chain target with
      | none => return none
      | some stationary =>
        match UnbiasedPlan.prepare stationary initial reward with
        | none => return none
        | some plan => return some (← plan.fromSource reader buffer)

end Stochastic.FiniteCoupling
