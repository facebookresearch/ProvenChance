-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.Unbiased.NativeLoop
@[expose] public section
namespace Stochastic.FiniteCoupling

/-- A finite first-meeting trace determines the complete unbounded loop
result, exact accumulated reward, meeting time, and final bit position. -/
theorem loop_of_first_meeting {N : Nat} (plan : UnbiasedPlan N) (bits : Nat → Bool)
    (states : Nat → CorrectionState N) (positions : Nat → Nat) (meeting : Nat)
    (met : (states meeting).pair.1=(states meeting).pair.2)
    (trace : ∀ j<meeting,
      correctionStep plan.reward plan.couplingCache (BitProgram.streamBit bits) (states j) (positions j)=
        some (.inr (states (j+1)),positions (j+1))) :
    Until.run (correctionStep plan.reward plan.couplingCache (BitProgram.streamBit bits))
      (states 0) (positions 0)=some (((states meeting).estimate,(states meeting).time),positions meeting) := by
  have finite : ∀ start remaining, start+remaining=meeting →
      Until.runBudget (correctionStep plan.reward plan.couplingCache (BitProgram.streamBit bits))
        (remaining+1) (states start) (positions start)=
          some (some ((states meeting).estimate,(states meeting).time),positions meeting) := by
    intro start remaining
    induction remaining generalizing start with
    | zero =>
      intro equality
      have hs : start=meeting := by omega
      subst start
      rw [Until.runBudget,Stochastic.CFTP.stateT_bind_apply,correctionStep_met plan bits _ _ met,Option.bind_some]
      exact Stochastic.CFTP.stateT_pure_apply _ _
    | succ remaining ih =>
      intro equality
      have earlier : start<meeting := by omega
      rw [Until.runBudget,Stochastic.CFTP.stateT_bind_apply,trace start earlier,Option.bind_some]
      exact ih (start+1) (by omega)
  exact Until.runBudget_stateT_some _ (meeting+1) (states 0) (positions 0)
    ((states meeting).estimate,(states meeting).time) (positions meeting)
    (finite 0 meeting (by omega))

end Stochastic.FiniteCoupling
