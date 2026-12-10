-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.BinaryMeanAnalysis
public import Stochastic.Numeric.AprioriMean
@[expose] public section
namespace Stochastic.BinaryMean
open Numeric.IEEE
open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators
theorem evaluate_roundoff (b n : Nat) (hnp : n ≤ BinaryGenerator.cardinal)
    (plan : MeanPlan n) (data : Fin (2^b) → Numeric.Budget.Value) (exact : Fin (2^b) → ℝ)
    (hrange : ∀ i, |(data i).represented| ≤ plan.range)
    (hinput : ∀ i, (data i).Related (exact i))
    (hconversion : ∀ i, (data i).radius ≤ plan.conversion) (seed : EntropyVector.Words 1) :
    (BinaryMean.evaluate b MeanOps.floating n hnp (fun i => (data i).floating) seed).isFinite = true ∧
      |real (BinaryMean.evaluate b MeanOps.floating n hnp (fun i => (data i).floating) seed) -
        BinaryMean.evaluate b MeanOps.real n hnp exact seed| ≤ (plan.radius : ℝ) := by
  let indices := BinaryMean.counters b n hnp seed
  let values := List.ofFn (fun i : Fin n => (data (indices i)).floating)
  let count : Numeric.Budget.Count values.length := ⟨n.toFloat, by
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
      BinaryMean.evaluate b MeanOps.floating n hnp (fun i => (data i).floating) seed := by
    rw [BinaryMean.evaluate_eq b, foldValues_eq_ofFn]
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
  have href : BinaryMean.evaluate b MeanOps.real n hnp exact seed =
      (∑ i : Fin n, exact (indices i)) / (n : ℝ) := BinaryMean.evaluate_real b _ _ _ _
  rw [hsum] at hm
  simp only [values, List.length_ofFn] at hm
  rw [href]
  have ht := abs_sub_le
    (real (BinaryMean.evaluate b MeanOps.floating n hnp (fun i => (data i).floating) seed))
    ((∑ i : Fin n, real (data (indices i)).floating) / (n : ℝ))
    ((∑ i : Fin n, exact (indices i)) / (n : ℝ))
  have hrad : (plan.radius : ℝ) = (plan.conversion : ℝ) +
      ((n : ℝ) + 1) * Model.unitRoundoffAt FloatFormat.binary64 * (plan.range : ℝ) +
        Model.underflowErrorAt FloatFormat.binary64 := by
    simp only [MeanPlan.radius, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one,
      unitRoundoff_cast, underflowAllowance_cast]
  rw [hrad]
  linarith [hm.2]

end Stochastic.BinaryMean
