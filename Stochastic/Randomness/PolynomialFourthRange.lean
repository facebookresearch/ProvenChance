-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.PolynomialFourth

@[expose] public section

/-! An oracle-free fourth-moment proxy from the declared input range. The
counter is continued by zero after its field horizon, so a dyadic epoch may
cross that horizon without shortening the executable stream contract. -/

namespace Stochastic.PolynomialGenerator

open MeasureTheory
open scoped BigOperators ENNReal

variable {p : Nat} [Fact p.Prime]

theorem population_fourth_le (data : Fin p → ℝ) (R : ℝ)
    (hdata : ∀ i, |data i| ≤ R) : populationFourth data ≤ 4*R^4 := by
  have hmean := Statistics.populationMean_abs_le (Nat.Prime.pos Fact.out) data R hdata
  have hcenter (i : Fin p) : |centeredData data i| ≤ 2*R := by
    exact (abs_sub (data i) (populationMean data)).trans (by linarith [hdata i])
  have hpoint (i : Fin p) : (centeredData data i)^4 ≤ 4*R^2*(centeredData data i)^2 := by
    have hsq : (centeredData data i)^2 ≤ 4*R^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg (centeredData data i)) (hcenter i) 2
      simpa only [sq_abs,mul_pow,show (2 : ℝ)^2 = 4 by norm_num] using h
    have h := mul_le_mul_of_nonneg_right hsq (sq_nonneg (centeredData data i))
    nlinarith
  rw [← centered_data_fourth]
  calc
    _ ≤ (Program.uniform p (Nat.Prime.pos Fact.out)).expect
        (fun i => 4*R^2*(centeredData data i)^2) := Program.expect_mono _ hpoint
    _ = 4*R^2*populationVariance data := by rw [Program.expect_mul,centered_data_second]
    _ ≤ 4*R^4 := by
      have h := mul_le_mul_of_nonneg_left
        (Statistics.populationVariance_le_sq (Nat.Prime.pos Fact.out) data R hdata)
        (by positivity : 0 ≤ 4*R^2)
      nlinarith

theorem fourth_numerator_le (data : Fin p → ℝ) (R : ℝ)
    (hdata : ∀ i, |data i| ≤ R) (n : Nat) (hn : 0 < n) :
    8192*((n : ℝ)*populationVariance data)^2+
      8*(n*populationFourth data+3*(n : ℝ)*((n : ℝ)-1)*(populationVariance data)^2) ≤
        8224*(n : ℝ)^2*R^4 := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hvariance : (populationVariance data)^2 ≤ R^4 := by
    have h := pow_le_pow_left₀ (populationVariance_nonneg (Nat.Prime.pos Fact.out) data)
      (Statistics.populationVariance_le_sq (Nat.Prime.pos Fact.out) data R hdata) 2
    simpa only [← pow_mul,show (2 : Nat)*2 = 4 by decide] using h
  have hcoefficient : 0 ≤ 8192*(n : ℝ)^2+24*(n : ℝ)*((n : ℝ)-1) := by positivity
  have hV := mul_le_mul_of_nonneg_left hvariance hcoefficient
  have hM := mul_le_mul_of_nonneg_left (population_fourth_le data R hdata)
    (by positivity : 0 ≤ 8*(n : ℝ))
  have hn2 : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  calc
    _ = (8192*(n : ℝ)^2+24*(n : ℝ)*((n : ℝ)-1))*(populationVariance data)^2+
      8*(n : ℝ)*populationFourth data := by ring
    _ ≤ (8192*(n : ℝ)^2+24*(n : ℝ)*((n : ℝ)-1))*R^4+8*(n : ℝ)*(4*R^4) := add_le_add hV hM
    _ = (8216*(n : ℝ)^2+8*(n : ℝ))*R^4 := by ring
    _ ≤ 8224*(n : ℝ)^2*R^4 := by
      have h := mul_le_mul_of_nonneg_right (by nlinarith :
        8216*(n : ℝ)^2+8*(n : ℝ) ≤ 8224*(n : ℝ)^2) (by positivity : 0 ≤ R^4)
      simpa only [mul_assoc] using h

theorem block_truncate {k : Nat} (data : Fin p → ℝ) (seed : Fin k → Fin p) (n : Nat) :
    RademacherMenshov.blockSum (fun i => centeredObservation data i seed) 0 n =
      RademacherMenshov.blockSum (fun i => centeredObservation data i seed) 0 (min n p) := by
  simp only [RademacherMenshov.blockSum,Nat.zero_add]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    exact hi.trans_le (Nat.min_le_left _ _)
  · intro i hi hnot
    simp only [Finset.mem_range] at hi hnot
    have hip : ¬i < p := by omega
    simp only [centeredObservation,hip,↓reduceDIte]

theorem tail_truncate (data : Fin p → ℝ) (n : Nat) (t : ℝ) :
    {seed : Fin 4 → Fin p | ∃ j : Nat, j ≤ n ∧ t ≤
      |RademacherMenshov.blockSum (fun i => centeredObservation data i seed) 0 j|} =
    {seed : Fin 4 → Fin p | ∃ j : Nat, j ≤ min n p ∧ t ≤
      |RademacherMenshov.blockSum (fun i => centeredObservation data i seed) 0 j|} := by
  ext seed
  constructor
  · rintro ⟨j,hj,hbad⟩
    refine ⟨min j p,min_le_min hj le_rfl,?_⟩
    rwa [← block_truncate data seed j]
  · rintro ⟨j,hj,hbad⟩
    exact ⟨j,hj.trans (Nat.min_le_left _ _),hbad⟩

/-- Constant-range maximal fourth tail, valid even for an epoch crossing the
finite field horizon. The exponent improves the confidence dependence to
the fourth root of the failure budget. -/
theorem maximal_fourth_range (hp : 4 ≤ p) (data : Fin p → ℝ) (R : ℝ)
    (hdata : ∀ i, |data i| ≤ R) (n : Nat) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    (seedLaw 4).real {seed | ∃ j : Nat, j ≤ n ∧ t ≤
      |RademacherMenshov.blockSum (fun i => centeredObservation (k := 4) data i seed) 0 j|} ≤
        8224*(n : ℝ)^2*R^4/t^4 := by
  rw [tail_truncate]
  have hmin : 0 < min n p := Nat.lt_min.mpr ⟨hn,Nat.Prime.pos Fact.out⟩
  apply (maximal_fourth_tail hp data (min n p) (Nat.min_le_right _ _) t ht).trans
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ t^4)
  apply (fourth_numerator_le data R hdata (min n p) hmin).trans
  have hm : (min n p : Nat) ≤ n := Nat.min_le_left _ _
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ((min n p : Nat) : ℝ)) (Nat.cast_le.mpr hm) 2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 8224))
    (by positivity : 0 ≤ R^4)

end Stochastic.PolynomialGenerator
