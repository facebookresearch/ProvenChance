-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Budget
public import Stochastic.MCMC.CFTP.Outcome
public import Stochastic.Randomness.AdditiveSymmetry
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

namespace Stochastic.CFTP
open Filter MeasureTheory
open scoped ENNReal Topology

theorem output_failure_tendsto {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N))
    (coalescence : noncoalescence positive maps < 1) :
    Tendsto (fun n => outputLaw positive maps n none) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one coalescence)
  · intro n; exact zero_le
  · intro n; exact output_failure_geometric positive maps n

theorem output_atom_tendsto {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N))
    (initial : PMF (Fin N)) (stationary : Stationary maps initial)
    (coalescence : noncoalescence positive maps < 1) (output : Fin N) :
    Tendsto (fun n => outputLaw positive maps n (some output)) atTop (𝓝 (initial output)) := by
  have hg := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one coalescence
  have hl : Tendsto (fun n => initial output-(noncoalescence positive maps)^n) atTop (𝓝 (initial output)) := by
    simpa only [tsub_zero] using ENNReal.Tendsto.sub
      (tendsto_const_nhds (x := initial output)) hg (Or.inl (initial.apply_ne_top output))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    apply tsub_le_iff_right.mpr
    have hb := (finite_budget_approximation positive maps initial stationary n).additive_symm.event_bound {some output}
    have he : (initial.map some) (some output) = initial output := by
      simp [PMF.map_apply,Option.some.injEq,tsum_fintype]
    simp only [one_mul,PMF.toOuterMeasure_apply_singleton,he] at hb
    exact hb.trans (add_le_add le_rfl (output_failure_geometric positive maps n))
  · intro n
    exact successful_atom_le_stationary positive maps initial stationary n output

theorem prefix_atom {N L : Nat} (positive : 0 < N) (images : Fin L → StateMap N)
    (choices : PMF (Fin L)) (n : Nat) (value : Option (Fin N)) :
    (ChoiceStream.measure choices) {source | prefixOutput positive images n source = value} =
      outputLaw positive (choices.map images) n value := by
  have h := congrArg (fun measure : Measure (Option (Fin N)) => measure {value})
    (prefixOutput_law positive images choices n)
  rw [Measure.map_apply (measurable_prefixOutput positive images n) (measurableSet_singleton value),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton value)] at h
  exact h

theorem prefix_acceptance_monotone {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (output : Fin N) :
    Monotone (fun n => {source | prefixOutput positive images n source = some output}) := by
  intro n bigger order source accepted
  exact prefixOutput_some_refines_le positive images source output order accepted

theorem prefix_failure_antitone {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) :
    Antitone (fun n => {source | prefixOutput positive images n source = none}) := by
  intro n bigger order source failed
  cases hc : prefixOutput positive images n source with
  | none => exact hc
  | some output =>
    have he := prefixOutput_some_refines_le positive images source output order hc
    rw [failed] at he
    cases he

/-- Almost-sure coalescence is proved for the constructed infinite joint law,
from the actual single-map noncoalescence probability. -/
theorem outcome_almost_sure_termination {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L))
    (coalescence : noncoalescence positive (choices.map images) < 1) :
    (ChoiceStream.measure choices) {source | outcome positive images source = none} = 0 := by
  rw [outcome_none_set]
  have ht := tendsto_measure_iInter_atTop (μ := ChoiceStream.measure choices)
    (fun n => (measurableSet_prefix positive images n none).nullMeasurableSet)
    (prefix_failure_antitone positive images) ⟨0,measure_ne_top _ _⟩
  have hl := output_failure_tendsto positive (choices.map images) coalescence
  have he : (fun n => outputLaw positive (choices.map images) n none) =
      (fun n => (ChoiceStream.measure choices) {source | prefixOutput positive images n source = none}) :=
    funext (fun n => (prefix_atom positive images choices n none).symm)
  rw [he] at hl
  exact tendsto_nhds_unique ht hl

/-- Every unbounded output atom has its stationary mass. No conditioning on
acceptance or asymptotic stationarity of a forward chain is assumed. -/
theorem outcome_some_measure {N L : Nat} (positive : 0 < N)
    (images : Fin L → StateMap N) (choices : PMF (Fin L)) (initial : PMF (Fin N))
    (stationary : Stationary (choices.map images) initial)
    (coalescence : noncoalescence positive (choices.map images) < 1) (output : Fin N) :
    (ChoiceStream.measure choices) {source | outcome positive images source = some output} = initial output := by
  rw [outcome_some_set]
  have ht := tendsto_measure_iUnion_atTop (μ := ChoiceStream.measure choices)
    (prefix_acceptance_monotone positive images output)
  have hl := output_atom_tendsto positive (choices.map images) initial stationary coalescence output
  have he : (fun n => outputLaw positive (choices.map images) n (some output)) =
      (fun n => (ChoiceStream.measure choices) {source | prefixOutput positive images n source = some output}) :=
    funext (fun n => (prefix_atom positive images choices n (some output)).symm)
  rw [he] at hl
  exact tendsto_nhds_unique ht hl

end Stochastic.CFTP
