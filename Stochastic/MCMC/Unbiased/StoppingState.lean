-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.StoppingTrace
public import Stochastic.MCMC.Unbiased.InitialStateBridge
public import Stochastic.MCMC.Unbiased.PairPresence
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory

noncomputable def retainedState {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (accepted : ∀ j, (trajectory plan j bits).1≠none) (n : Nat) : CorrectionState N :=
  ⟨retainedPair plan bits accepted n,partialQQ plan bits n,n+1⟩

theorem partialQQ_succ_pair {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (accepted : ∀ j, (trajectory plan j bits).1≠none) (n : Nat) :
    partialQQ plan bits (n+1)=partialQQ plan bits n+
      plan.reward[(retainedPair plan bits accepted (n+1)).1.val]-
      plan.reward[(retainedPair plan bits accepted (n+1)).2.val] := by
  rw [partialQQ]
  unfold correctionQQ
  rw [← retainedPair_some plan bits accepted (n+1)]
  ring

/-- The actual loop state advances along the same adaptive trajectory, with
its exact rational correction and cumulative source position. -/
theorem retainedState_step {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (accepted : ∀ j, (trajectory plan j bits).1≠none) (n : Nat)
    (unmet : ¬met (trajectory plan n bits).1) :
    correctionStep plan.reward plan.couplingCache (BitProgram.streamBit bits)
      (retainedState plan bits accepted n) (position plan bits n)=
        some (.inr (retainedState plan bits accepted (n+1)),position plan bits (n+1)) := by
  have pairUnmet : (retainedPair plan bits accepted n).1≠(retainedPair plan bits accepted n).2 := by
    rw [← retainedPair_some plan bits accepted n] at unmet
    exact unmet
  have native := native_step_of_accepted plan bits n (retainedPair plan bits accepted n)
    (retainedPair plan bits accepted (n+1)) (retainedPair_some plan bits accepted n).symm
    (retainedPair_some plan bits accepted (n+1)).symm
  have h := correctionStep_continue plan bits (retainedState plan bits accepted n)
    (position plan bits n) (position plan bits (n+1)) (retainedPair plan bits accepted (n+1)) pairUnmet native
  simpa only [retainedState,partialQQ_succ_pair plan bits accepted n] using h

end Stochastic.FiniteCoupling.LaggedTrajectory
