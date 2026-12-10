-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.GaussianBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace Stochastic.GaussianSeries

open MeasureTheory Finset
open scoped BigOperators

def coefficientLower : ℚ := 39894228040143267793 / 100000000000000000000
def coefficientUpper : ℚ := 39894228040143267795 / 100000000000000000000

theorem coefficient_bounds :
    (coefficientLower : ℝ) ≤ (Real.sqrt (2*Real.pi))⁻¹ ∧
      (Real.sqrt (2*Real.pi))⁻¹ ≤ (coefficientUpper : ℝ) := by
  have hs : 0 < Real.sqrt (2*Real.pi) := by positivity
  have he := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
  have hpL := Real.pi_gt_d20
  have hpU := Real.pi_lt_d20
  norm_num only [coefficientLower, coefficientUpper, Rat.cast_div, Rat.cast_ofNat]
  constructor
  · rw [← one_div]
    apply (le_div_iff₀ hs).mpr
    nlinarith
  · rw [← one_div]
    apply (div_le_iff₀ hs).mpr
    nlinarith

/-- The complex exponential remainder theorem also bounds the real exponential
at negative arguments, where cancellation in the integrated series matters. -/
theorem exp_remainder (z : ℝ) (n : Nat) (h : |z| / (n+1) ≤ 1/2) :
    |Real.exp z - ∑ k ∈ range n, z^k / k.factorial| ≤
      |z|^n / n.factorial * 2 := by
  have hc : ‖(z : ℂ)‖ / (n.succ : ℝ) ≤ 1/2 := by
    simpa only [Nat.cast_succ, Complex.norm_real, Real.norm_eq_abs] using h
  convert Complex.exp_bound' (n := n) hc using 1 <;> norm_cast

noncomputable def series (n : Nat) (t : ℝ) : ℝ :=
  ∑ k ∈ range n, (-t^2/2)^k / k.factorial

/-- Exact rational integral of the truncated exponential series. -/
def primitive (n : Nat) (x : ℚ) : ℚ :=
  ∑ k ∈ range n, (-1/2 : ℚ)^k * x^(2*k+1) / (k.factorial * (2*k+1))

def remainder (n : Nat) (x : ℚ) : ℚ :=
  2*x*(x^2/2)^n / n.factorial

theorem integral_series (n : Nat) (x : ℚ) :
    (∫ t in (0 : ℝ)..(x : ℝ), series n t) = (primitive n x : ℝ) := by
  unfold series primitive
  rw [intervalIntegral.integral_finsetSum]
  · push_cast
    apply sum_congr rfl
    intro k _
    have he : (fun t : ℝ => (-t^2/2)^k / k.factorial) =
        (fun t => ((-1/2 : ℝ)^k / k.factorial) * t^(2*k)) := by
      funext t
      rw [show -t^2/2 = (-1/2 : ℝ)*t^2 by ring, mul_pow, ← pow_mul]
      ring
    rw [he, intervalIntegral.integral_const_mul, _root_.integral_pow]
    simp only [zero_pow (by omega : 2*k+1 ≠ 0), sub_zero]
    push_cast
    field_simp
  · intro k _
    exact (by fun_prop : Continuous (fun t : ℝ => (-t^2/2)^k / k.factorial)).intervalIntegrable _ _

theorem integral_remainder (n : Nat) (x : ℚ) (hx : 0 ≤ x)
    (hn : (x^2/2 : ℚ) / (n+1) ≤ 1/2) :
    |(∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t^2/2)) - (primitive n x : ℝ)| ≤
      (remainder n x : ℝ) := by
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hnR : ((x : ℝ)^2/2) / ((n : ℝ)+1) ≤ 1/2 := by
    have hc := Rat.cast_le (K := ℝ).mpr hn
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one] using hc
  have hi : IntervalIntegrable (fun t : ℝ => Real.exp (-t^2/2)) volume 0 x :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-t^2/2))).intervalIntegrable _ _
  have hp : IntervalIntegrable (series n) volume 0 x :=
    (by unfold series; fun_prop : Continuous (series n)).intervalIntegrable _ _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (x : ℝ))
    (f := fun t : ℝ => Real.exp (-t^2/2) - series n t)
    (C := ((x : ℝ)^2/2)^n / n.factorial * 2) (by
      intro t ht
      rw [Set.uIoc_of_le hxR] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have hts : t^2 ≤ (x : ℝ)^2 := by nlinarith [ht.2]
      have hz : |-(t^2)/2| = t^2/2 := by
        rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hc : |-(t^2)/2| / ((n : ℝ)+1) ≤ 1/2 := by
        rw [hz]
        exact (div_le_div_of_nonneg_right (by linarith : t^2/2 ≤ (x : ℝ)^2/2)
          (by positivity)).trans hnR
      change |Real.exp (-t^2/2) - series n t| ≤ _
      apply (exp_remainder (-t^2/2) n hc).trans
      rw [hz]
      gcongr)
  rw [intervalIntegral.integral_sub hi hp, integral_series] at hb
  have he : (remainder n x : ℝ) =
      (((x : ℝ)^2/2)^n / n.factorial * 2) * |(x : ℝ)-0| := by
    unfold remainder
    push_cast
    rw [sub_zero, abs_of_nonneg hxR]
    ring
  rw [he]
  exact hb

/-- Both endpoints use outward bounds. The lower integral is clipped at zero;
the upper endpoint follows from the same rigorous integrated remainder. -/
def point (n : Nat) (x : ℚ) (hx : 0 ≤ x)
    (hn : (x^2/2 : ℚ) / (n+1) ≤ 1/2) : GaussianBounds.Point where
  x := x
  lower := 1/2 + coefficientLower * max 0 (primitive n x - remainder n x)
  upper := 1/2 + coefficientUpper * (primitive n x + remainder n x)
  sound := by
    have hb := abs_le.mp (integral_remainder n x hx hn)
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t^2/2) :=
      intervalIntegral.integral_nonneg (by exact_mod_cast hx) (fun _ _ => (Real.exp_pos _).le)
    have hL : max (0 : ℝ) ((primitive n x : ℝ) - remainder n x) ≤
        ∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t^2/2) := max_le hnonneg (by linarith [hb.1])
    have hU : (∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t^2/2)) ≤
        (primitive n x : ℝ) + remainder n x := by linarith [hb.2]
    have hcdf : GaussianCDF.cdf x = 1/2 + (Real.sqrt (2*Real.pi))⁻¹ *
        (∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-t^2/2)) := by
      rw [GaussianCDF.cdf_integral]
      simp only [GaussianCDF.density, intervalIntegral.integral_const_mul]
    rw [hcdf]
    push_cast
    constructor
    · exact add_le_add_right (mul_le_mul coefficient_bounds.1 hL
        (le_max_left _ _) (by positivity)) _
    · exact add_le_add_right (mul_le_mul coefficient_bounds.2 hU hnonneg
        (by norm_num [coefficientUpper])) _

def checkedPoint (n : Nat) (x : ℚ) : Option GaussianBounds.Point :=
  if h : 0 ≤ x ∧ (x^2/2 : ℚ) / (n+1) ≤ 1/2 then
    some (point n x h.1 h.2)
  else none

/-- A configurable grid whose endpoints all carry CDF proofs. Invalid series
parameters omit points rather than manufacture an unproved bound. -/
def grid (terms points : Nat) (step : ℚ) : Array GaussianBounds.Point :=
  let positive := (Array.range (points+1)).filterMap
    (fun (k : Nat) => checkedPoint terms ((k : ℚ)*step))
  (positive.reverse.map GaussianBounds.reflect) ++ positive

end Stochastic.GaussianSeries
