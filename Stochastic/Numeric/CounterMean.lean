-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.AprioriMean
public import Stochastic.Randomness.CounterFold

@[expose] public section

/-! A deterministic forward-error bound for any counter stream, including
polynomial seeds. The counter need not be random. The executed summation term
is bounded for every counter after input/count preflight; no exact sample sum
or reference trajectory is executed by the floating algorithm. -/

namespace Stochastic.Numeric.IEEE

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

theorem counter_mean_roundoff {p n : Nat} (hnp : n ≤ p)
    (plan : MeanPlan n) (data : Fin p → Budget.Value) (exact : Fin p → ℝ)
    (hrange : ∀ i, |(data i).represented| ≤ plan.range)
    (hinput : ∀ i, (data i).Related (exact i))
    (hconversion : ∀ i, (data i).radius ≤ plan.conversion) (counter : Fin p → Fin p) :
    (CounterFold.evaluate MeanOps.floating n hnp (fun i => (data i).floating) counter).isFinite = true ∧
      |real (CounterFold.evaluate MeanOps.floating n hnp (fun i => (data i).floating) counter) -
        CounterFold.evaluate MeanOps.real n hnp exact counter| ≤ (plan.radius : ℝ) := by
  let indices : Fin n → Fin p := fun i => counter (Fin.castLE hnp i)
  let values := List.ofFn (fun i : Fin n => (data (indices i)).floating)
  let count : Budget.Count values.length := ⟨n.toFloat, by
    simpa only [values, List.length_ofFn] using plan.count_decoding⟩
  have hfinite : ∀ x ∈ values, x.isFinite = true := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact finite_of_decode (data (indices i)).decoding
  have hR : ∀ x ∈ values, |real x| ≤ (plan.range : ℝ) := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [real_of_decode (data (indices i)).decoding]
    exact_mod_cast hrange (indices i)
  have hp : 2 * (values.length : ℝ) * (plan.range : ℝ) ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [← maxFinite_cast]
    simp only [values, List.length_ofFn]
    exact_mod_cast plan.overflow_bound
  have hm := mean_roundoff_of_range values (by simpa [values] using plan.positive)
    count plan.range (Rat.cast_nonneg.mpr plan.range_nonneg) hfinite hR hp
  have heq : mean values count =
      CounterFold.evaluate MeanOps.floating n hnp (fun i => (data i).floating) counter := by
    rw [CounterFold.evaluate_eq, foldValues_eq_ofFn]
    have hvalues : values = (List.ofFn indices).map (fun i => (data i).floating) := by
      rw [List.map_ofFn]
      rfl
    change values.foldl (· + ·) 0.0 / n.toFloat =
      (List.ofFn indices).foldl (fun total i => total + (data i).floating) 0.0 / n.toFloat
    rw [hvalues, List.foldl_map]
  rw [heq] at hm
  refine ⟨hm.1, ?_⟩
  have he := average_input_error plan.positive
    (fun i => real (data (indices i)).floating) (fun i => exact (indices i)) plan.conversion (by
      intro i
      rw [real_of_decode (data (indices i)).decoding]
      exact (hinput (indices i)).trans (Rat.cast_le.mpr (hconversion (indices i))))
  have hsum : (values.map real).sum = ∑ i : Fin n, real (data (indices i)).floating := by
    simp only [values, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  have href : CounterFold.evaluate MeanOps.real n hnp exact counter =
      (∑ i : Fin n, exact (indices i)) / (n : ℝ) := CounterFold.evaluate_real _ _ _ _
  rw [hsum] at hm
  simp only [values, List.length_ofFn] at hm
  rw [href]
  have ht := abs_sub_le
    (real (CounterFold.evaluate MeanOps.floating n hnp (fun i => (data i).floating) counter))
    ((∑ i : Fin n, real (data (indices i)).floating) / (n : ℝ))
    ((∑ i : Fin n, exact (indices i)) / (n : ℝ))
  have hrad : (plan.radius : ℝ) = (plan.conversion : ℝ) +
      ((n : ℝ) + 1) * Model.unitRoundoffAt FloatFormat.binary64 * (plan.range : ℝ) +
        Model.underflowErrorAt FloatFormat.binary64 := by
    simp only [MeanPlan.radius, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one,
      unitRoundoff_cast, underflowAllowance_cast]
  rw [hrad]
  linarith [hm.2]

end Stochastic.Numeric.IEEE
