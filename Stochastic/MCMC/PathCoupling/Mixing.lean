-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.PathCoupling.Iteration
public import Stochastic.MCMC.PathCoupling.Event
@[expose] public section
namespace Stochastic.FiniteCoupling
open MeasureTheory
open scoped ENNReal

/-- Exact finite transition iterates have a certified all-event distance bound. -/
theorem path_iteration_approximation {N : Nat} {rows : Fin N → Speculative.Mass N}
    {edge : Fin N → Fin N → Prop} {distance : Fin N → Fin N → ℚ} {rate : ℚ}
    (edgeCouplings : LocalCouplings rows edge distance rate)
    (self : ∀ a, distance a a = 0) (triangle : ∀ a b c, distance a c ≤ distance a b+distance b c)
    (paths : ∀ a b, Path edge a b) (shortest : ∀ a b, (paths a b).length distance=distance a b)
    (rate_nonnegative : 0 ≤ rate) (distance_nonnegative : ∀ a b, 0 ≤ distance a b)
    (separated : ∀ a b, a ≠ b → 1 ≤ distance a b) (n : Nat) (a b : Fin N) :
    LawApproximation (iterate rows n (Speculative.Mass.pure a)).pmf
      (iterate rows n (Speculative.Mass.pure b)).pmf 1
      (ENNReal.ofReal ((rate^n*distance a b : ℚ) : ℝ)) := by
  let joint := coupledIterate rows (fun x y => (paths x y).coupling edgeCouplings) n a b
  have base := joint.approximation distance distance_nonnegative separated
  constructor
  intro event
  exact (base.event_bound event).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by
    exact_mod_cast path_iteration_contraction edgeCouplings self triangle paths shortest rate_nonnegative n a b)))

/-- Mathlib uses twice probability total variation. This theorem states the
usual TV convention and its explicit exponential convergence bound. -/
theorem path_iteration_tv {N : Nat} {rows : Fin N → Speculative.Mass N}
    {edge : Fin N → Fin N → Prop} {distance : Fin N → Fin N → ℚ} {rate : ℚ}
    (edgeCouplings : LocalCouplings rows edge distance rate)
    (self : ∀ a, distance a a = 0) (triangle : ∀ a b c, distance a c ≤ distance a b+distance b c)
    (paths : ∀ a b, Path edge a b) (shortest : ∀ a b, (paths a b).length distance=distance a b)
    (rate_nonnegative : 0 ≤ rate) (distance_nonnegative : ∀ a b, 0 ≤ distance a b)
    (separated : ∀ a b, a ≠ b → 1 ≤ distance a b) (n : Nat) (a b : Fin N) :
    tvDist (iterate rows n (Speculative.Mass.pure a)).pmf.toMeasure
      (iterate rows n (Speculative.Mass.pure b)).pmf.toMeasure/2 ≤ ((rate^n*distance a b : ℚ) : ℝ) := by
  apply LawApproximation.probability_tv_le _
    (by exact_mod_cast mul_nonneg (pow_nonneg rate_nonnegative n) (distance_nonnegative a b))
  exact path_iteration_approximation edgeCouplings self triangle paths shortest rate_nonnegative distance_nonnegative separated n a b

end Stochastic.FiniteCoupling
