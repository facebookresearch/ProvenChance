-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import ProvenChance

@[expose] public section

namespace Stochastic.RandAlgBench

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option maxHeartbeats 1000000

/-! Paired proof tasks: each pair has exactly the same mathematical statement.
The manual member disables ProvenChance's side-condition tactic; it still uses
the same proven library interfaces and Mathlib arithmetic. Heartbeat counts
measure elaboration work, not execution cost or a universal speedup claim. -/

theorem discrete_measurability_auto (n : Nat) (f : (Fin n → ℚ) → ℝ) : Measurable f := by
  stoch_measurability

theorem discrete_measurability_manual (n : Nat) (f : (Fin n → ℚ) → ℝ) : Measurable f :=
  Measurable.of_discrete

theorem nonlinear_drift_measurability_auto :
    Measurable (fun xy : ℝ × ℝ => xy.1 - xy.2 / (1 + xy.1^2)) := by
  stoch_measurability

theorem nonlinear_drift_measurability_manual :
    Measurable (fun xy : ℝ × ℝ => xy.1 - xy.2 / (1 + xy.1^2)) := by
  exact measurable_fst.sub (measurable_snd.div (measurable_const.add (measurable_fst.pow_const 2)))

theorem finite_integrability_auto (n : Nat) (p : Program (Fin n)) (f : Fin n → ℝ) :
    Integrable f p.law.toMeasure := by
  stoch_integrability

theorem finite_integrability_manual (n : Nat) (p : Program (Fin n)) (f : Fin n → ℝ) :
    Integrable f p.law.toMeasure := by
  exact Program.integrable_law p f

variable {Base α : Type*} [MeasurableSpace Base] [MeasurableSpace α]
  (μ : Nat → Measure Base) [∀ i, IsProbabilityMeasure (μ i)]

theorem finite_prefix_freshness_auto (n : Nat) (f : (Fin n → Base) → α) (hf : Measurable f) :
    IndepFun (DependentValue.prefixValue n f hf).realize
      (DependentValue.sample (Base := Base) (n+1)).realize (Measure.infinitePi μ) := by
  stoch_independence

theorem finite_prefix_freshness_manual (n : Nat) (f : (Fin n → Base) → α) (hf : Measurable f) :
    IndepFun (DependentValue.prefixValue n f hf).realize
      (DependentValue.sample (Base := Base) (n+1)).realize (Measure.infinitePi μ) := by
  apply DependentValue.fresh
  simp only [DependentValue.sites_prefix, Finset.mem_range, not_lt]
  omega

theorem assembled_freshness_auto (n : Nat) :
    IndepFun ((DependentValue.sample (Base := Base) (3*n)).zip
      (DependentValue.sample (Base := Base) (3*n+1))).realize
      (DependentValue.sample (Base := Base) (3*n+2)).realize (Measure.infinitePi μ) := by
  stoch_independence

theorem assembled_freshness_manual (n : Nat) :
    IndepFun ((DependentValue.sample (Base := Base) (3*n)).zip
      (DependentValue.sample (Base := Base) (3*n+1))).realize
      (DependentValue.sample (Base := Base) (3*n+2)).realize (Measure.infinitePi μ) := by
  apply DependentValue.fresh
  simp only [DependentValue.sites_zip, DependentValue.sites_sample,
    Finset.mem_union, Finset.mem_singleton, not_or]
  omega

theorem symbolic_prefix_freshness_auto (n : Nat) :
    IndepFun (FootprintValue.coordinate Base n).realize
      (FootprintValue.history Base n).realize (Measure.infinitePi μ) := by
  simp only [FootprintValue.coordinate, FootprintValue.history]
  stoch_set_independence

theorem symbolic_prefix_freshness_manual (n : Nat) :
    IndepFun (FootprintValue.coordinate Base n).realize
      (FootprintValue.history Base n).realize (Measure.infinitePi μ) := by
  apply FootprintValue.independent
  simp only [FootprintValue.coordinate, FootprintValue.history,
    Set.disjoint_singleton_left, Set.mem_Iio, not_lt, le_refl]

theorem conditional_prefix_auto (n : Nat) :
    HasCondDistrib (FootprintValue.coordinate Base n).realize
      (FootprintValue.history Base n).realize
      (Kernel.const (Fin n → Base) ((Measure.infinitePi μ).map
        (FootprintValue.coordinate Base n).realize)) (Measure.infinitePi μ) := by
  simp only [FootprintValue.coordinate, FootprintValue.history]
  stoch_conditional

theorem conditional_prefix_manual (n : Nat) :
    HasCondDistrib (FootprintValue.coordinate Base n).realize
      (FootprintValue.history Base n).realize
      (Kernel.const (Fin n → Base) ((Measure.infinitePi μ).map
        (FootprintValue.coordinate Base n).realize)) (Measure.infinitePi μ) := by
  apply FootprintValue.conditional
  simp only [FootprintValue.coordinate, FootprintValue.history,
    Set.disjoint_singleton_left, Set.mem_Iio, not_lt, le_refl]

def threeCoins : Program Bool := rand do
  let first ← sample[2]
  let second ← sample[2]
  let third ← sample[2]
  return decide (first.val = 0 ∧ second.val = 0 ∧ third.val = 0)

theorem three_coin_probability_auto : threeCoins.exactProb id = (1/8 : ℚ≥0) := by
  with_unfolding_all decide

theorem three_coin_probability_manual : threeCoins.exactProb id = (1/8 : ℚ≥0) := by
  change (Program.draw 2 (by decide) (fun first => Program.draw 2 (by decide)
    (fun second => Program.draw 2 (by decide) (fun third => Program.pure
      (decide (first.val = 0 ∧ second.val = 0 ∧ third.val = 0)))))).exactProb id = _
  simp only [Program.exactProb, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

end Stochastic.RandAlgBench
