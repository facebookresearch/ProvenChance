-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.CategoricalCost
public import Stochastic.Sampling.FairBitStream
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace Stochastic.CategoricalDigits
open Filter MeasureTheory
open scoped Topology BigOperators

theorem Table.failure_tendsto {M : Nat} (table : Table M) :
    Tendsto (fun fuel => ((BitProgram.program (table.sampler fuel)).law none).toReal)
      atTop (𝓝 0) := by
  have h : Tendsto (fun fuel : Nat => ((M-1 : Nat) : ℝ)/(2:ℝ)^fuel) atTop (𝓝 0) := by
    have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).const_mul ((M-1 : Nat) : ℝ)
    simpa only [div_pow,one_pow,div_eq_mul_inv,one_mul,inv_pow,mul_zero] using hg
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) (table.failure_bound) h

theorem Table.accepted_tendsto {M : Nat} (table : Table M) (i : Fin M) :
    Tendsto (fun fuel => ((BitProgram.program (table.sampler fuel)).law (some i)).toReal)
      atTop (𝓝 ((table.weights i : ℝ)/(table.denominator : ℝ))) := by
  have hg : Tendsto (fun fuel : Nat => (1:ℝ)/(2:ℝ)^fuel) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1))
  have he := squeeze_zero (fun fuel => (table.accepted_deficit fuel i).1)
    (fun fuel => (table.accepted_deficit fuel i).2.le) hg
  have ht := (tendsto_const_nhds (x := (table.weights i : ℝ)/(table.denominator : ℝ))).sub he
  simpa only [sub_sub_cancel,sub_zero] using ht

def Table.prefixRun {M : Nat} (table : Table M) (fuel : Nat) (bits : Nat → Bool) :
    Option (Fin M) × Nat :=
  table.observe fuel 0 ⟨0,by rw [table.active_initial]; decide⟩ bits

theorem Table.prefixRun_refines {M : Nat} (table : Table M) (fuel : Nat)
    (bits : Nat → Bool) (h : (table.prefixRun fuel bits).1 ≠ none) :
    table.prefixRun (fuel+1) bits = table.prefixRun fuel bits :=
  table.observe_refines fuel 0 _ bits h

theorem Table.prefixRun_refines_le {M : Nat} (table : Table M) {fuel bigger : Nat}
    (hle : fuel ≤ bigger) (bits : Nat → Bool) (h : (table.prefixRun fuel bits).1 ≠ none) :
    table.prefixRun bigger bits = table.prefixRun fuel bits := by
  induction bigger, hle using Nat.le_induction with
  | base => rfl
  | succ bigger _ ih =>
    rw [table.prefixRun_refines bigger bits (by rw [ih]; exact h),ih]

noncomputable def Table.outcome {M : Nat} (table : Table M) (bits : Nat → Bool) : Option (Fin M) := by
  classical
  exact if h : ∃ fuel, (table.prefixRun fuel bits).1 ≠ none then
    (table.prefixRun (Nat.find h) bits).1
  else none

theorem Table.outcome_of_accepted {M : Nat} (table : Table M) (fuel : Nat)
    (bits : Nat → Bool) (h : (table.prefixRun fuel bits).1 ≠ none) :
    table.outcome bits = (table.prefixRun fuel bits).1 := by
  classical
  have hex : ∃ budget, (table.prefixRun budget bits).1 ≠ none := ⟨fuel,h⟩
  rw [Table.outcome,dite_eq_left hex]
  exact congrArg Prod.fst (table.prefixRun_refines_le (Nat.find_min' hex h) bits (Nat.find_spec hex)).symm

theorem Table.outcome_some_iff {M : Nat} (table : Table M) (bits : Nat → Bool) (i : Fin M) :
    table.outcome bits = some i ↔ ∃ fuel, (table.prefixRun fuel bits).1 = some i := by
  classical
  constructor
  · intro h
    unfold Table.outcome at h
    split_ifs at h with hex
    exact ⟨Nat.find hex,h⟩
  · rintro ⟨fuel,h⟩
    rw [table.outcome_of_accepted fuel bits (by rw [h]; exact Option.some_ne_none i),h]

theorem Table.outcome_none_iff {M : Nat} (table : Table M) (bits : Nat → Bool) :
    table.outcome bits = none ↔ ∀ fuel, (table.prefixRun fuel bits).1 = none := by
  classical
  constructor
  · intro h fuel
    by_contra hn
    have he := table.outcome_of_accepted fuel bits hn
    rw [h] at he
    exact hn he.symm
  · intro h
    unfold Table.outcome
    rw [dite_eq_right (by simpa only [not_exists,not_not] using h)]

end Stochastic.CategoricalDigits
