-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.LaggedPosition
public import Stochastic.MCMC.Unbiased.FiniteEstimate
@[expose] public section
namespace Stochastic.FiniteCoupling

/-- All checked pair tables are cached once, exactly as in the running sampler. -/
def UnbiasedPlan.couplingCache {N : Nat} (plan : UnbiasedPlan N) :
    Vector (CategoricalDigits.Weights (N*N)) (N*N) :=
  Vector.ofFn (fun i : Fin (N*N) =>
    let pair := (pairEquiv N N).symm i
    (plan.stationary.chain.coupling pair.1 pair.2).mass.rationalWeights.cachedNormalized)

theorem UnbiasedPlan.couplingCache_at {N : Nat} (plan : UnbiasedPlan N) (pair : Fin N × Fin N) :
    plan.couplingCache[(pairEquiv N N pair).val]=BitStream.weights plan.stationary.chain pair := by
  rw [UnbiasedPlan.couplingCache,Vector.getElem_ofFn]
  change (plan.stationary.chain.coupling ((pairEquiv N N).symm (pairEquiv N N pair)).1
    ((pairEquiv N N).symm (pairEquiv N N pair)).2).mass.rationalWeights.cachedNormalized=_
  rw [Equiv.symm_apply_apply]
  rfl

/-- At meeting the actual loop returns its stored accumulator and time
without consuming another random bit. -/
theorem correctionStep_met {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (state : CorrectionState N) (position : Nat) (meeting : state.pair.1=state.pair.2) :
    correctionStep plan.reward plan.couplingCache (BitProgram.streamBit bits) state position=
      some (.inl (state.estimate,state.time),position) := by
  unfold correctionStep
  rw [ite_eq_left meeting]
  exact Stochastic.CFTP.stateT_pure_apply _ _

/-- The continuation branch is the same cached pair draw, followed by the
exact rational correction, retaining its native source position. -/
theorem correctionStep_continue {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (state : CorrectionState N) (position nextPosition : Nat) (next : Fin N × Fin N)
    (unmet : state.pair.1≠state.pair.2)
    (accepted : AdaptiveCategorical.nativeStep (LaggedTrajectory.pairMass plan) LaggedTrajectory.pairUpdate
      (BitProgram.streamBit bits) state.pair position=some (next,nextPosition)) :
    correctionStep plan.reward plan.couplingCache (BitProgram.streamBit bits) state position=
      some (.inr ⟨next,state.estimate+plan.reward[next.1.val]-plan.reward[next.2.val],state.time+1⟩,nextPosition) := by
  unfold AdaptiveCategorical.nativeStep at accepted
  rw [Stochastic.CFTP.stateT_bind_apply] at accepted
  change ((BitStream.weights plan.stationary.chain state.pair).runUnbounded (BitProgram.streamBit bits) position).bind
    (fun result => some ((pairEquiv N N).symm result.1.1,result.2))=some (next,nextPosition) at accepted
  cases execution : (BitStream.weights plan.stationary.chain state.pair).runUnbounded (BitProgram.streamBit bits) position with
  | none => rw [execution,Option.bind_none] at accepted; cases accepted
  | some result =>
    rw [execution,Option.bind_some] at accepted
    have equality := Option.some.inj accepted
    have pairEquality : (pairEquiv N N).symm result.1.1=next := congrArg Prod.fst equality
    have positionEquality : result.2=nextPosition := congrArg Prod.snd equality
    unfold correctionStep
    rw [ite_eq_right unmet,Stochastic.CFTP.stateT_bind_apply,UnbiasedPlan.couplingCache_at,execution,Option.bind_some]
    rw [Stochastic.CFTP.stateT_pure_apply]
    simp only [pairEquality,positionEquality]

end Stochastic.FiniteCoupling
