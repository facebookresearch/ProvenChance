-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Adaptive.TrackedPresence
public import Stochastic.MCMC.Unbiased.Trajectory
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory

/-- Exact stored pair masses selected by the adaptive lagged trajectory. -/
def pairMass {N : Nat} (plan : UnbiasedPlan N) (pair : Fin N × Fin N) : Speculative.Mass (N*N) :=
  (plan.stationary.chain.coupling pair.1 pair.2).mass

def pairUpdate {N : Nat} (_ : Fin N × Fin N) (choice : Fin (N*N)) : Fin N × Fin N :=
  (pairEquiv N N).symm choice

noncomputable def initialPosition {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) : Nat :=
  AdaptiveCategorical.streamPosition (Initialization.mass plan) Initialization.update [] bits 3

theorem tracked_trajectory_eq {N : Nat} (plan : UnbiasedPlan N) (n : Nat) (bits : Nat → Bool) :
    AdaptiveCategorical.Tracked.trajectory (pairMass plan) pairUpdate (initialState plan) (initialSource plan) n bits=
      trajectory plan n bits := by
  have outputEq : AdaptiveCategorical.output (pairMass plan) pairUpdate=BitStream.output plan.stationary.chain := by
    funext state bits
    cases state <;> rfl
  have suffixEq : AdaptiveCategorical.suffix (pairMass plan)=BitStream.suffix plan.stationary.chain := by
    funext state bits
    cases state <;> rfl
  unfold AdaptiveCategorical.Tracked.trajectory trajectory
  rw [outputEq,suffixEq]

/-- The pair loop starts at the consumed position of the actual three draws. -/
theorem initialSource_at_position {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) :
    initialSource plan bits=FairBitStream.suffix (initialPosition plan bits) bits :=
  AdaptiveCategorical.source_at_position (Initialization.mass plan) Initialization.update [] bits 3

noncomputable def position {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) : Nat → Nat :=
  AdaptiveCategorical.Tracked.position (pairMass plan) pairUpdate (initialState plan) (initialSource plan)
    (initialPosition plan) bits

/-- Every retained source is exactly the suffix of the original stream at
its actual cumulative bit consumption. -/
theorem source_at_position {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) (n : Nat) :
    (trajectory plan n bits).2=FairBitStream.suffix (position plan bits n) bits := by
  simpa only [position,tracked_trajectory_eq] using AdaptiveCategorical.Tracked.source_at_position (pairMass plan) pairUpdate (initialState plan) (initialSource plan)
    (initialPosition plan) (initialSource_at_position plan) bits n

/-- Accepted semantic pairs imply the exact written native pair step. -/
theorem native_step_of_accepted {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) (n : Nat)
    (state next : Fin N × Fin N)
    (previous : (trajectory plan n bits).1=some state)
    (accepted : (trajectory plan (n+1) bits).1=some next) :
    AdaptiveCategorical.nativeStep (pairMass plan) pairUpdate (BitProgram.streamBit bits) state (position plan bits n)=
      some (next,position plan bits (n+1)) := by
  simpa only [position] using AdaptiveCategorical.Tracked.successful_step (pairMass plan) pairUpdate (initialState plan) (initialSource plan)
    (initialPosition plan) (initialSource_at_position plan) bits n state next
    (by simpa only [tracked_trajectory_eq] using previous) (by simpa only [tracked_trajectory_eq] using accepted)

/-- A successful later pair proves success of the initial pair and all
required earlier adaptive steps. -/
theorem successful_prefixes {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool) (n : Nat)
    (state : Fin N × Fin N) (accepted : (trajectory plan n bits).1=some state) :
    ∀ j≤n, (trajectory plan j bits).1≠none := by
  simpa only [tracked_trajectory_eq] using AdaptiveCategorical.Tracked.successful_prefixes (pairMass plan) pairUpdate (initialState plan) (initialSource plan)
    bits n state (by simpa only [tracked_trajectory_eq] using accepted)

end Stochastic.FiniteCoupling.LaggedTrajectory
