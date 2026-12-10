-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.StoppingState
@[expose] public section
namespace Stochastic.FiniteCoupling.LaggedTrajectory

/-- On every faithfully meeting trajectory, the written unbounded sampler
returns the exact finite accumulator, meeting time, and original bit position. -/
theorem sample_of_meeting {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (faithful : ∀ n, met (trajectory plan n bits).1 → met (trajectory plan (n+1) bits).1)
    (meeting : ∃ n, met (trajectory plan n bits).1) :
    ∃ n, plan.sample (BitProgram.streamBit bits) 0=
      some ((partialQQ plan bits n,n+1),position plan bits n) ∧
      estimate plan bits=(partialQQ plan bits n : ℝ) := by
  classical
  let n := Nat.find meeting
  have metAt : met (trajectory plan n bits).1 := Nat.find_spec meeting
  have accepted := all_pairs_of_meeting plan bits faithful meeting
  have stateMet : (retainedState plan bits accepted n).pair.1=(retainedState plan bits accepted n).pair.2 := by
    rw [← retainedPair_some plan bits accepted n] at metAt
    exact metAt
  have loop := loop_of_first_meeting plan bits (retainedState plan bits accepted) (position plan bits) n stateMet
    (fun j hj => retainedState_step plan bits accepted j (Nat.find_min meeting hj))
  have initialPair : initialState plan bits=some (retainedPair plan bits accepted 0) :=
    (retainedPair_some plan bits accepted 0).symm
  obtain ⟨x0,history⟩ := initial_history_of_pair plan bits (retainedPair plan bits accepted 0) initialPair
  have native := Initialization.nativeTriple_of_history plan bits x0
    (retainedPair plan bits accepted 0).2 (retainedPair plan bits accepted 0).1 history
  have stateEq := initial_state_eq plan bits x0 (retainedPair plan bits accepted 0).2
    (retainedPair plan bits accepted 0).1 history
  refine ⟨n,?_,estimate_eq_partialQQ plan bits faithful n metAt⟩
  rw [UnbiasedPlan.sample_equation,native,Option.bind_some,stateEq]
  exact loop

end Stochastic.FiniteCoupling.LaggedTrajectory
