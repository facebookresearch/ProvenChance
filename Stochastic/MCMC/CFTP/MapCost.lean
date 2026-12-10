-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.ProbabilityLimit
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
@[expose] public section
namespace Stochastic.CFTP
open MeasureTheory
open scoped ENNReal

/-- One map is charged for every prefix that has not yet coalesced. Infinite
noncoalescence retains infinite cost instead of returning a finite sentinel. -/
noncomputable def mapCharge {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (n : Nat) : (Nat → Fin L) → ENNReal :=
  {source | prefixOutput positive images n source=none}.indicator (fun _ => 1)

noncomputable def mapCost {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) : ENNReal := ∑' n, mapCharge positive images n source

theorem measurable_mapCharge {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N) (n : Nat) :
    Measurable (mapCharge positive images n) :=
  measurable_const.indicator (measurableSet_prefix positive images n none)

theorem mapCost_expectation {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (choices : PMF (Fin L)) :
    (∫⁻ source, mapCost positive images source ∂ChoiceStream.measure choices)=
      ∑' n, outputLaw positive (choices.map images) n none := by
  unfold mapCost
  rw [lintegral_tsum (fun n => (measurable_mapCharge positive images n).aemeasurable)]
  apply tsum_congr
  intro n
  exact (lintegral_indicator_one (μ := ChoiceStream.measure choices)
    (measurableSet_prefix positive images n none)).trans (prefix_atom positive images choices n none)

/-- The expected number of backward maps is bounded by the reciprocal of the
checked one-step coalescence probability. -/
theorem mapCost_geometric_bound {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (choices : PMF (Fin L)) :
    (∫⁻ source, mapCost positive images source ∂ChoiceStream.measure choices) ≤
      (1-noncoalescence positive (choices.map images))⁻¹ := by
  rw [mapCost_expectation,← ENNReal.tsum_geometric]
  exact tsum_le_tsum (fun n => output_failure_geometric positive (choices.map images) n)

end Stochastic.CFTP
