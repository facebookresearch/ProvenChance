-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.MCMC.CFTP.Law
public import Mathlib.Topology.Instances.ENNReal.Lemmas
@[expose] public section

namespace Stochastic.CFTP
open MeasureTheory
open scoped ENNReal

theorem StateMap.older_coalescence {N : Nat} (positive : 0 < N)
    (recent older : StateMap N) (output : Fin N)
    (h : older.collapse positive = some output) :
    (recent.prepend older).collapse positive = some (recent.apply output) := by
  apply (StateMap.collapse_some positive _ _).mpr
  intro state
  rw [StateMap.apply_prepend,(StateMap.collapse_some positive older output).mp h state]

theorem StateMap.failed_prepend {N : Nat} (positive : 0 < N)
    (recent older : StateMap N) (h : (recent.prepend older).collapse positive = none) :
    recent.collapse positive = none ∧ older.collapse positive = none := by
  constructor
  · cases hc : recent.collapse positive with
    | none => rfl
    | some output =>
      have he := StateMap.coalescence_preserved positive recent older output hc
      rw [h] at he
      cases he
  · cases hc : older.collapse positive with
    | none => rfl
    | some output =>
      have he := StateMap.older_coalescence positive recent older output hc
      rw [h] at he
      cases he

noncomputable def noncoalescence {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N)) : ENNReal :=
  maps.toOuterMeasure {map | map.collapse positive = none}

theorem noncoalescence_le_one {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N)) :
    noncoalescence positive maps ≤ 1 := LawApproximation.probability_le_one _ _

theorem noncoalescence_composition {N : Nat} (positive : 0 < N)
    (recent older : PMF (StateMap N)) :
    noncoalescence positive (recent.bind (fun map => older.map map.prepend)) ≤
      noncoalescence positive recent * noncoalescence positive older := by
  classical
  unfold noncoalescence
  rw [PMF.toOuterMeasure_bind_apply]
  have hm (map : StateMap N) :
      (older.map map.prepend).toOuterMeasure {result | result.collapse positive = none} ≤
        (if map.collapse positive = none then older.toOuterMeasure {result | result.collapse positive = none} else 0) := by
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hc : map.collapse positive = none
    · rw [ite_eq_left hc]
      apply OuterMeasure.mono
      intro result hresult
      exact (StateMap.failed_prepend positive map result hresult).2
    · rw [ite_eq_right hc]
      have he : map.prepend ⁻¹' {result | result.collapse positive = none} = ∅ := by
        ext result
        constructor
        · intro hr
          exact False.elim (hc (StateMap.failed_prepend positive map result hr).1)
        · intro hr
          cases hr
      rw [he,measure_empty]
  calc
    _ ≤ ∑' map, recent map * (if map.collapse positive = none then
        older.toOuterMeasure {result | result.collapse positive = none} else 0) := by
      apply tsum_le_tsum
      intro map
      simpa only [mul_comm] using (mul_le_mul_left (hm map) (recent map))
    _ = _ := by
      rw [PMF.toOuterMeasure_apply recent {map | map.collapse positive = none},← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro map
      cases hc : map.collapse positive with
      | none => simp [Set.indicator,hc]
      | some output => simp [Set.indicator,hc]

theorem geometric_noncoalescence {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N)) (n : Nat) :
    noncoalescence positive (mapLaw maps n) ≤ (noncoalescence positive maps)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact noncoalescence_le_one positive _
  | succ n ih =>
    rw [mapLaw,pow_succ']
    exact (noncoalescence_composition positive maps (mapLaw maps n)).trans
      (by simpa only [mul_comm] using (mul_le_mul_left ih (noncoalescence positive maps)))

/-- The exact failure budget comes from the probability of a shared map that
fails to coalesce, rather than a user-supplied CFTP success hypothesis. -/
theorem output_failure_geometric {N : Nat} (positive : 0 < N) (maps : PMF (StateMap N)) (n : Nat) :
    outputLaw positive maps n none ≤ (noncoalescence positive maps)^n := by
  cases n with
  | zero =>
    change (PMF.pure (none : Option (Fin N))) none ≤ _
    rw [PMF.pure_apply_self,pow_zero]
  | succ n =>
    rw [outputLaw,ite_eq_right (Nat.succ_ne_zero n)]
    have he : ((mapLaw maps (n+1)).map (StateMap.collapse positive)) none =
        noncoalescence positive (mapLaw maps (n+1)) := by
      rw [PMF.map_apply]
      unfold noncoalescence
      rw [PMF.toOuterMeasure_apply]
      apply tsum_congr
      intro map
      cases hc : map.collapse positive with
      | none => simp [Set.indicator,hc]
      | some output => simp [Set.indicator,hc]
    rw [he]
    exact geometric_noncoalescence positive maps (n+1)

end Stochastic.CFTP
