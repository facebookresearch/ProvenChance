-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.Apriori
public import Stochastic.Randomness.Pairwise

@[expose] public section

/-!
# A-priori bounds for the executed affine-counter mean

The same `PairwiseGenerator.evaluate MeanOps.floating` term is executed and
bounded. A preflight plan checks the count and input range; its theorem proves
that all reachable arithmetic operations are finite. Only input conversion is
measured. No rational sample sum or reference trajectory is executed.
-/

namespace Stochastic.Numeric.IEEE

open FloatLib.Floats.Formats.BinaryInterchange
open scoped BigOperators

def unitRoundoff : ℚ := 1 / 2 ^ 53
def underflowAllowance : ℚ := 1 / 2 ^ 1075
def maxFinite : ℚ := (2 ^ 53 - 1 : ℚ) * 2 ^ 971

theorem unitRoundoff_cast : (unitRoundoff : ℝ) = Model.unitRoundoffAt FloatFormat.binary64 := by
  rw [Model.unitRoundoffAt_eq]
  change ((1 / 2 ^ 53 : ℚ) : ℝ) = (2 : ℝ) ^ (-53 : ℤ)
  norm_num

theorem underflowAllowance_cast : (underflowAllowance : ℝ) =
    Model.underflowErrorAt FloatFormat.binary64 := by
  rw [Model.underflowErrorAt_eq]
  change ((1 / 2 ^ 1075 : ℚ) : ℝ) = (2 : ℝ) ^ (-1075 : ℤ)
  norm_num

set_option exponentiation.threshold 1100 in
set_option maxRecDepth 8192 in
theorem maxFinite_cast : (maxFinite : ℝ) = Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
  have h : Model.toRat? (Model.posMaxFinite FloatFormat.binary64) = some maxFinite := by
    with_unfolding_all decide
  exact (Model.Algebraic.toReal_of_toRat?_eq_some h).symm

/-- A numerical plan fixed before the first sampled observation. -/
structure MeanPlan (n : Nat) where
  positive : 0 < n
  range : ℚ
  range_nonneg : 0 ≤ range
  conversion : ℚ
  conversion_nonneg : 0 ≤ conversion
  count_decoding : rationalValue n.toFloat = some (n : ℚ)
  overflow_bound : 2 * (n : ℚ) * range ≤ maxFinite

def MeanPlan.checked (n : Nat) (R conversion : ℚ) : Option (MeanPlan n) :=
  if hn : 0 < n then
    if hR : 0 ≤ R then
      if hc : 0 ≤ conversion then
        if hd : rationalValue n.toFloat = some (n : ℚ) then
          if hp : 2 * (n : ℚ) * R ≤ maxFinite then some ⟨hn, R, hR, conversion, hc, hd, hp⟩
          else none
        else none
      else none
    else none
  else none

def MeanPlan.radius {n : Nat} (plan : MeanPlan n) : ℚ :=
  plan.conversion + ((n : ℚ) + 1) * unitRoundoff * plan.range + underflowAllowance

theorem MeanPlan.radius_nonneg {n : Nat} (plan : MeanPlan n) : 0 ≤ plan.radius := by
  unfold MeanPlan.radius
  have hu : 0 ≤ unitRoundoff := by norm_num [unitRoundoff]
  have he : 0 ≤ underflowAllowance := by unfold underflowAllowance; positivity
  exact add_nonneg (add_nonneg plan.conversion_nonneg
    (mul_nonneg (mul_nonneg (by positivity) hu) plan.range_nonneg)) he

/-- Relate the forward fold used by native counters to the finite list used
only in the proof of FloatLib's summation bound. -/
theorem foldValues_eq_ofFn {α β : Type*} (step : α → β → α)
    (n : Nat) (initial : α) (values : Fin n → β) :
    Program.foldValues step n initial values = (List.ofFn values).foldl step initial := by
  induction n generalizing initial with
  | zero => rfl
  | succ n ih => rw [Program.foldValues, List.ofFn_succ, List.foldl_cons, ih]

theorem average_input_error {n : Nat} (hn : 0 < n) (represented exact : Fin n → ℝ)
    (r : ℝ) (hr : ∀ i, |represented i - exact i| ≤ r) :
    |(∑ i, represented i) / (n : ℝ) - (∑ i, exact i) / (n : ℝ)| ≤ r := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hnR]
  apply (div_le_iff₀ hnR).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hr i)

/-- A deterministic a-priori guarantee for every seed, with no arithmetic
failure premise and no exact-shadow sum. The input relation includes decimal
conversion error, which is paid once in the mean radius. -/
theorem evaluate_roundoff {p n : Nat} [Fact p.Prime] (hnp : n ≤ p)
    (plan : MeanPlan n) (data : Fin p → Budget.Value) (exact : Fin p → ℝ)
    (hrange : ∀ i, |(data i).represented| ≤ plan.range)
    (hinput : ∀ i, (data i).Related (exact i))
    (hconversion : ∀ i, (data i).radius ≤ plan.conversion) (seed : Fin p × Fin p) :
    (PairwiseGenerator.evaluate MeanOps.floating n hnp (fun i => (data i).floating) seed).isFinite = true ∧
      |real (PairwiseGenerator.evaluate MeanOps.floating n hnp (fun i => (data i).floating) seed) -
        PairwiseGenerator.evaluate MeanOps.real n hnp exact seed| ≤ (plan.radius : ℝ) := by
  let indices := PairwiseGenerator.counters n hnp seed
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
      PairwiseGenerator.evaluate MeanOps.floating n hnp (fun i => (data i).floating) seed := by
    rw [PairwiseGenerator.evaluate_eq, foldValues_eq_ofFn]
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
  have href : PairwiseGenerator.evaluate MeanOps.real n hnp exact seed =
      (∑ i : Fin n, exact (indices i)) / (n : ℝ) := PairwiseGenerator.evaluate_real _ _ _ _
  rw [hsum] at hm
  simp only [values, List.length_ofFn] at hm
  rw [href]
  have ht := abs_sub_le
    (real (PairwiseGenerator.evaluate MeanOps.floating n hnp (fun i => (data i).floating) seed))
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
