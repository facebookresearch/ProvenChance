-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.CachedLaw
public import Stochastic.MCMC.CFTP.Geometric
@[expose] public section

namespace Stochastic.CFTP
open scoped ENNReal

/-- The implemented stopping loop has a geometric all-event error budget.
Failure remains an explicit outcome and is included in the same contract. -/
theorem runBudget_approximation {N : Nat} (positive : 0 < N)
    (maps : PMF (StateMap N)) (initial : PMF (Fin N))
    (stationary : Stationary maps initial) (budget : Nat) :
    LawApproximation (runBudget (m := PMF) positive maps budget)
      (initial.map some) 1 ((noncoalescence positive maps)^budget) := by
  rw [runBudget_law]
  constructor
  intro event
  exact ((finite_budget_approximation positive maps initial stationary budget).event_bound event).trans
    (add_le_add le_rfl (output_failure_geometric positive maps budget))

/-- A kernel certificate may replace the exact noncoalescence mass by a
checked upper bound without asserting an unrelated output law. -/
theorem runBudget_approximation_of_noncoalescence {N : Nat} (positive : 0 < N)
    (maps : PMF (StateMap N)) (initial : PMF (Fin N))
    (stationary : Stationary maps initial) (q : ENNReal)
    (upper : noncoalescence positive maps ≤ q) (budget : Nat) :
    LawApproximation (runBudget (m := PMF) positive maps budget)
      (initial.map some) 1 (q^budget) := by
  constructor
  intro event
  exact ((runBudget_approximation positive maps initial stationary budget).event_bound event).trans
    (add_le_add le_rfl (pow_le_pow_left' upper budget))

end Stochastic.CFTP
