-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.MapStoppingCost
@[expose] public section
namespace Stochastic.CFTP
open MeasureTheory
open scoped ENNReal

/-- Cost is the actual stopping source position; divergence has infinite cost. -/
noncomputable def executedMapCost {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) : ENNReal :=
  match unboundedMaps positive images source with
  | none => ∞
  | some result => result.2

theorem mapCost_of_divergence {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) (diverges : unboundedMaps positive images source=none) :
    mapCost positive images source=∞ := by
  have output : outcome positive images source=none := by
    have h := unboundedMaps_output positive images source
    rw [diverges] at h
    exact h.symm
  have prefixes := (outcome_none_iff positive images source).mp output
  have charges : ∀ n, mapCharge positive images n source=(1 : ENNReal) := by
    intro n
    simp only [mapCharge,Set.indicator_apply,Set.mem_ofPred_eq,prefixes n,ite_true]
  unfold mapCost
  simp_rw [charges]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- The survival-charge series equals the cost of the executed loop on every
source, including nontermination. -/
theorem executedMapCost_eq {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (source : Nat → Fin L) : executedMapCost positive images source=mapCost positive images source := by
  cases h : unboundedMaps positive images source with
  | none =>
    rw [executedMapCost,h]
    exact (mapCost_of_divergence positive images source h).symm
  | some result =>
    rw [executedMapCost,h]
    exact (mapCost_of_execution positive images source result.1 result.2 h).symm

theorem measurable_executedMapCost {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N) :
    Measurable (executedMapCost positive images) := by
  rw [show executedMapCost positive images=mapCost positive images from funext (executedMapCost_eq positive images)]
  change Measurable (fun source => ∑' n, mapCharge positive images n source)
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  apply Measurable.iSup
  intro n
  exact (Finset.range n).measurable_sum (fun i _ => measurable_mapCharge positive images i)

/-- The geometric bound now concerns the actual unbounded runner's cost. -/
theorem executedMapCost_geometric_bound {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (choices : PMF (Fin L)) :
    (∫⁻ source, executedMapCost positive images source ∂ChoiceStream.measure choices) ≤
      (1-noncoalescence positive (choices.map images))⁻¹ := by
  simp_rw [executedMapCost_eq]
  exact mapCost_geometric_bound positive images choices

end Stochastic.CFTP
