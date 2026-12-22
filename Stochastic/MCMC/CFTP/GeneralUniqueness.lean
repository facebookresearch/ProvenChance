-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.General
public import Stochastic.MCMC.CFTP.ProbabilityLimit
@[expose] public section

namespace Stochastic.CFTP
open Filter MeasureTheory
open scoped ENNReal Topology

/-- Every accepted atom of the π-free CFTP law is dominated by any invariant
distribution. This needs neither a one-step nor a fixed-block tail bound. -/
theorem coalescedLaw_le_stationary {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (coalescence : AlmostSureCoalescence positive images choices)
    (target : PMF (Fin N)) (stationary : Stationary (choices.map images) target)
    (output : Fin N) :
    coalescedLaw positive images choices coalescence output ≤ target output := by
  change generalOutcomeLaw positive images choices (some output) ≤ _
  rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (some output)),
    generalOutcomeLaw_measure, Measure.map_apply (measurable_outcome positive images)
      (measurableSet_singleton (some output))]
  change (ChoiceStream.measure choices) {source | outcome positive images source = some output} ≤ _
  rw [outcome_some_set]
  have limit := tendsto_measure_iUnion_atTop (μ := ChoiceStream.measure choices)
    (prefix_acceptance_monotone positive images output)
  apply le_of_tendsto limit
  apply Eventually.of_forall
  intro n
  change (ChoiceStream.measure choices) {source | prefixOutput positive images n source = some output} ≤ _
  rw [prefix_atom]
  exact successful_atom_le_stationary positive (choices.map images) target stationary n output

/-- Almost-sure backward coalescence identifies the unique invariant law.
A subsequently proved Gibbs or other stationary law is therefore the exact
target of the same unconditioned CFTP execution. -/
theorem coalescedLaw_eq_stationary {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (coalescence : AlmostSureCoalescence positive images choices)
    (target : PMF (Fin N)) (stationary : Stationary (choices.map images) target) :
    coalescedLaw positive images choices coalescence = target := by
  let sampled := coalescedLaw positive images choices coalescence
  have dominated (output : Fin N) : sampled output ≤ target output :=
    coalescedLaw_le_stationary positive images choices coalescence target stationary output
  apply PMF.ext
  intro output
  apply le_antisymm (dominated output)
  by_contra exceeds
  have strict : sampled output < target output := lt_of_not_ge exceeds
  have impossible := ENNReal.tsum_lt_tsum (by rw [sampled.tsum_coe]; exact ENNReal.one_ne_top)
    dominated strict
  rw [sampled.tsum_coe, target.tsum_coe] at impossible
  exact (lt_irrefl (1 : ℝ≥0∞)) impossible

end Stochastic.CFTP
