-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.NativeInitialization
public import Stochastic.MCMC.Unbiased.LaggedPosition
@[expose] public section
namespace Stochastic.FiniteCoupling

/-- Initial stored estimator state, with its actual lagged correction and
one initial transition already counted. -/
def initialCorrectionState {N : Nat} (plan : UnbiasedPlan N) (triple : Fin N × Fin N × Fin N) : CorrectionState N :=
  ⟨(triple.2.2,triple.2.1),plan.reward[triple.1.val]+plan.reward[triple.2.2.val]-plan.reward[triple.2.1.val],1⟩

/-- The running estimator's initialization is the same native three-draw
program used by the stream-law proof. -/
theorem UnbiasedPlan.sample_equation {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) (start : Nat) :
    plan.sample (BitProgram.streamBit bits) start=
      (Initialization.nativeTriple plan (BitProgram.streamBit bits) start).bind (fun result =>
        Until.run (correctionStep plan.reward
          (Vector.ofFn (fun i : Fin (N*N) =>
            let pair := (pairEquiv N N).symm i
            (plan.stationary.chain.coupling pair.1 pair.2).mass.rationalWeights.cachedNormalized))
          (BitProgram.streamBit bits)) (initialCorrectionState plan result.1) result.2) := by
  simp only [UnbiasedPlan.sample,Initialization.nativeTriple,initialCorrectionState,
    Stochastic.CFTP.stateT_bind_apply,Stochastic.CFTP.stateT_pure_apply,Option.bind_assoc,Option.bind_some]

end Stochastic.FiniteCoupling
