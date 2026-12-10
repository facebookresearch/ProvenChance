-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.AdaptiveOracle
@[expose] public section
namespace Stochastic.OracleProgram
universe u v w
variable {ι : Type u} {β : Type v} {α : Type w}

/-- Postprocessing an oracle result introduces no additional oracle queries. -/
def map (f : α → Bool) : OracleProgram ι β α → OracleProgram ι β Bool
  | .pure value => .pure (f value)
  | .query point next => .query point (fun reply => map f (next reply))

theorem map_run (f : α → Bool) (program : OracleProgram ι β α) (oracle : ι → β) :
    (program.map f).run oracle=f (program.run oracle) := by
  induction program with
  | pure value => rfl
  | query point next ih => exact ih (oracle point)

theorem map_trace (f : α → Bool) (program : OracleProgram ι β α) (oracle : ι → β) :
    (program.map f).trace oracle=((program.trace oracle).1,f (program.trace oracle).2) := by
  induction program with
  | pure value => rfl
  | query point next ih => simp only [map,trace,ih]

theorem map_within [DecidableEq ι] (f : α → Bool) (program : OracleProgram ι β α)
    (k : Nat) (bound : program.Within k) : (program.map f).Within k := by
  intro oracle
  simpa only [map_trace,footprint] using bound oracle

/-- Exact acceptance gap for this explicit algorithm/test distinguisher.
It is a value derived from the two complete oracle laws, rather than an
asserted cryptographic security parameter. -/
noncomputable def advantage (program : OracleProgram ι β Bool)
    (actual ideal : PMF (ι → β)) : ℝ :=
  |((actual.map program.run) true).toReal-((ideal.map program.run) true).toReal|

theorem advantage_nonnegative (program : OracleProgram ι β Bool) (actual ideal : PMF (ι → β)) :
    0≤program.advantage actual ideal := abs_nonneg _

theorem transfer (program : OracleProgram ι β α) (test : α → Bool)
    (actual ideal : PMF (ι → β)) :
    ((actual.map (fun oracle => test (program.run oracle))) true).toReal≤
      ((ideal.map (fun oracle => test (program.run oracle))) true).toReal+
      (program.map test).advantage actual ideal := by
  have same : (program.map test).run=(fun oracle => test (program.run oracle)) :=
    funext (fun oracle => program.map_run test oracle)
  simp only [advantage,same]
  have h := le_abs_self
    (((actual.map (fun oracle => test (program.run oracle))) true).toReal-
      ((ideal.map (fun oracle => test (program.run oracle))) true).toReal)
  linarith

/-- Any bound proved for the ideal execution transfers with exactly the
advantage of the explicit, query-budget-preserving distinguisher. -/
theorem transfer_bound (program : OracleProgram ι β α) (test : α → Bool)
    (actual ideal : PMF (ι → β)) (bound : ℝ)
    (ideal_bound : ((ideal.map (fun oracle => test (program.run oracle))) true).toReal≤bound) :
    ((actual.map (fun oracle => test (program.run oracle))) true).toReal≤
      bound+(program.map test).advantage actual ideal :=
  (program.transfer test actual ideal).trans (add_le_add ideal_bound le_rfl)

end Stochastic.OracleProgram
