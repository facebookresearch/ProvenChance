-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.OracleDistinguisher
public import Stochastic.Randomness.AdaptiveRounding
@[expose] public section
namespace Stochastic.AdaptiveRounding
open scoped ENNReal

/-- This oracle distinguisher executes the actual adaptive stored-binary64
rounding program, including invalid cells and its complete optional output. -/
def Plan.distinguisher {State : Type} (plan : Plan State) (steps : Nat) (initial : State)
    (test : Option State → Bool) :
    OracleProgram (Fin BinaryGenerator.cardinal) (Fin BinaryGenerator.cardinal) Bool :=
  (plan.program steps initial).map test

theorem Plan.distinguisher_run {State : Type} (plan : Plan State) (steps : Nat)
    (initial : State) (test : Option State → Bool) (oracle) :
    (plan.distinguisher steps initial test).run oracle=test (plan.run oracle steps initial) := by
  rw [Plan.distinguisher,OracleProgram.map_run,plan.run_eq_program]

theorem Plan.distinguisher_budget {State : Type} (plan : Plan State) (steps : Nat)
    (initial : State) (test : Option State → Bool) :
    (plan.distinguisher steps initial test).Within steps :=
  OracleProgram.map_within test _ _ (plan.within steps initial)

/-- A concrete keyed implementation supplies its complete oracle law. The
exact distinguisher advantage is computed from that law and the uniform
random-function experiment; no pseudorandomness claim is assumed here. -/
noncomputable def Plan.prfAdvantage {State : Type} (plan : Plan State) (steps : Nat)
    (initial : State) (test : Option State → Bool)
    (actual : PMF (Fin BinaryGenerator.cardinal → Fin BinaryGenerator.cardinal)) : ℝ :=
  (plan.distinguisher steps initial test).advantage actual
    (OracleProgram.randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive)

theorem Plan.prf_transfer {State : Type} (plan : Plan State) (steps : Nat)
    (initial : State) (test : Option State → Bool)
    (actual : PMF (Fin BinaryGenerator.cardinal → Fin BinaryGenerator.cardinal)) :
    ((actual.map (fun oracle => test (plan.run oracle steps initial))) true).toReal≤
      (((OracleProgram.randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
        (fun oracle => test (plan.run oracle steps initial))) true).toReal+
      plan.prfAdvantage steps initial test actual := by
  have h := (plan.program steps initial).transfer test actual
    (OracleProgram.randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive)
  simpa only [← plan.run_eq_program,Plan.prfAdvantage,Plan.distinguisher] using h

/-- The fresh/random-function tail theorem and its explicit distinguisher
transfer without multiplying the error by the number of rounding steps. -/
theorem Plan.prf_transfer_bound {State : Type} (plan : Plan State) (steps : Nat)
    (initial : State) (test : Option State → Bool)
    (actual : PMF (Fin BinaryGenerator.cardinal → Fin BinaryGenerator.cardinal))
    (bound : ℝ)
    (fresh_bound : (((OracleProgram.randomFunctionLaw BinaryGenerator.cardinal BinaryGenerator.cardinal_positive).map
      (fun oracle => test (plan.run oracle steps initial))) true).toReal≤bound) :
    ((actual.map (fun oracle => test (plan.run oracle steps initial))) true).toReal≤
      bound+plan.prfAdvantage steps initial test actual :=
  (plan.prf_transfer steps initial test actual).trans (add_le_add fresh_bound le_rfl)

end Stochastic.AdaptiveRounding
