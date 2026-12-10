-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.Residue

@[expose] public section

/-! Range-only bounds let execution report a guarantee without computing the
population mean or variance as an oracle. The variance estimate is deliberately
conservative; it is a bound, not an empirical-variance plug-in. -/

namespace Stochastic.Statistics

open scoped BigOperators

theorem populationMean_abs_le {m : Nat} (hm : 0 < m) (data : Fin m → ℝ)
    (R : ℝ) (hdata : ∀ i, |data i| ≤ R) : |populationMean data| ≤ R := by
  unfold populationMean
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_div, abs_of_pos hmR]
  apply (div_le_iff₀ hmR).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hdata i)

theorem populationVariance_le {m : Nat} (hm : 0 < m) (data : Fin m → ℝ)
    (R : ℝ) (hR : 0 ≤ R) (hdata : ∀ i, |data i| ≤ R) : populationVariance data ≤ 4 * R ^ 2 := by
  have hmean := populationMean_abs_le hm data R hdata
  have hsq : ∀ i, (data i - populationMean data) ^ 2 ≤ 4 * R ^ 2 := by
    intro i
    have h := (abs_sub_le (data i) 0 (populationMean data))
    simp only [sub_zero, zero_sub, abs_neg] at h
    have hi := hdata i
    nlinarith [sq_abs (data i - populationMean data), abs_nonneg (data i - populationMean data)]
  unfold populationVariance
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  apply (div_le_iff₀ hmR).mpr
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsq i)

theorem residue_bias_le (p m : Nat) (hp : 0 < p) (hm : 0 < m) (data : Fin m → ℚ)
    (R : ℚ) (hR : 0 ≤ R) (hdata : ∀ i, |data i| ≤ R) :
    |Residue.mean p m hm data - rationalPopulationMean data| ≤ 2 * (m : ℚ) * R / (p : ℚ) := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcast : (p : ℚ) = ((p / m : Nat) : ℚ) * m + ((p % m : Nat) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod' p m).symm
  have hs : (m : ℚ) * rationalPopulationMean data = ∑ i, data i := by
    unfold rationalPopulationMean
    field_simp
  have hid : Residue.mean p m hm data - rationalPopulationMean data =
      ((∑ i : Fin (p % m), data (Fin.castLE (Nat.le_of_lt (Nat.mod_lt p hm)) i)) -
        ((p % m : Nat) : ℚ) * rationalPopulationMean data) / (p : ℚ) := by
    apply (eq_div_iff hpQ).mpr
    unfold Residue.mean Residue.momentSum
    rw [sub_mul, div_mul_cancel₀ _ hpQ]
    rw [hcast]
    nlinarith [hs]
  have hmean : |rationalPopulationMean data| ≤ R := by
    have h := populationMean_abs_le hm (fun i => (data i : ℝ)) (R : ℝ) (by
      intro i
      exact_mod_cast hdata i)
    rw [← rationalPopulationMean_cast] at h
    exact_mod_cast h
  have hprefix : |∑ i : Fin (p % m), data (Fin.castLE (Nat.le_of_lt (Nat.mod_lt p hm)) i)| ≤
      ((p % m : Nat) : ℚ) * R := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hdata (Fin.castLE _ i))
  rw [hid, abs_div, abs_of_pos (show (0 : ℚ) < p by exact_mod_cast hp)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  have ht := abs_sub_le
    (∑ i : Fin (p % m), data (Fin.castLE (Nat.le_of_lt (Nat.mod_lt p hm)) i)) 0
    (((p % m : Nat) : ℚ) * rationalPopulationMean data)
  simp only [sub_zero, zero_sub, abs_neg, abs_mul,
    abs_of_nonneg (show (0 : ℚ) ≤ ((p % m : Nat) : ℚ) by positivity)] at ht
  have hr : ((p % m : Nat) : ℚ) ≤ m := by exact_mod_cast (Nat.mod_lt p hm).le
  have hprod := mul_le_mul_of_nonneg_left hmean
    (show (0 : ℚ) ≤ ((p % m : Nat) : ℚ) by positivity)
  have hmul := mul_le_mul_of_nonneg_right hr hR
  linarith

end Stochastic.Statistics
