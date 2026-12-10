-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.GaussianSeries
@[expose] public section
namespace Stochastic.GaussianEnclosure
open MeasureTheory Finset GaussianSeries
open scoped BigOperators

structure Normalization where
  lower : ℚ
  upper : ℚ
  nonneg : 0 ≤ lower
  sound : (lower : ℝ) ≤ (Real.sqrt (2*Real.pi))⁻¹ ∧
    (Real.sqrt (2*Real.pi))⁻¹ ≤ (upper : ℝ)

theorem Normalization.upper_nonneg (normalization : Normalization) : 0 ≤ normalization.upper := by
  have hl : (0 : ℝ) ≤ normalization.lower := by exact_mod_cast normalization.nonneg
  have h : (0 : ℝ) ≤ normalization.upper := hl.trans (normalization.sound.1.trans normalization.sound.2)
  exact_mod_cast h

def point (normalization : Normalization) (n : Nat) (x : ℚ) (hx : 0 ≤ x)
    (hn : (x^2/2 : ℚ) / (n+1) ≤ 1/2) : GaussianBounds.Point where
  x := x
  lower := 1/2 + normalization.lower * max 0 (primitive n x - remainder n x)
  upper := 1/2 + normalization.upper * (primitive n x + remainder n x)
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
    · exact add_le_add_right (mul_le_mul normalization.sound.1 hL
        (le_max_left _ _) (by positivity)) _
    · exact add_le_add_right (mul_le_mul normalization.sound.2 hU hnonneg
        (by exact_mod_cast normalization.upper_nonneg)) _

theorem primitive_upper (n : Nat) (x : ℚ) (hx : 0 ≤ x)
    (hn : (x^2/2 : ℚ)/(n+1) ≤ 1/2) :
    primitive n x ≤ x+remainder n x := by
  have herror := (abs_le.mp (integral_remainder n x hx hn)).1
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hi : IntervalIntegrable (fun t : ℝ => Real.exp (-t^2/2)) volume 0 x :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-t^2/2))).intervalIntegrable _ _
  have hupper := intervalIntegral.integral_mono_on hxR hi intervalIntegrable_const
    (fun t (_ : t ∈ Set.Icc (0 : ℝ) (x : ℝ)) =>
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]) : Real.exp (-t^2/2) ≤ 1))
  rw [intervalIntegral.integral_const] at hupper
  simp only [sub_zero, smul_eq_mul, mul_one] at hupper
  have hc : (primitive n x : ℝ) ≤ (x : ℝ)+(remainder n x : ℝ) := by linarith
  exact_mod_cast hc

theorem point_width (normalization : Normalization) (n : Nat) (x : ℚ) (hx : 0 ≤ x)
    (hn : (x^2/2 : ℚ)/(n+1) ≤ 1/2) :
    (point normalization n x hx hn).upper-(point normalization n x hx hn).lower ≤
      (normalization.upper-normalization.lower)*x+
        2*normalization.upper*remainder n x := by
  have hpu := primitive_upper n x hx hn
  have hmax := le_max_right (0 : ℚ) (primitive n x-remainder n x)
  have hgap : 0 ≤ normalization.upper-normalization.lower := by
    have h : (normalization.lower : ℝ) ≤ normalization.upper :=
      normalization.sound.1.trans normalization.sound.2
    exact sub_nonneg.mpr (by exact_mod_cast h)
  have hm := mul_le_mul_of_nonneg_left hmax normalization.nonneg
  have hu := mul_le_mul_of_nonneg_left hpu hgap
  dsimp only [point]
  nlinarith

theorem cdf_lipschitz (x y : ℝ) : |GaussianCDF.cdf y-GaussianCDF.cdf x| ≤ |y-x| := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (GaussianCDF.density_integrable.intervalIntegrable (a := 0) (b := x))
    (GaussianCDF.density_integrable.intervalIntegrable (a := x) (b := y))
  have he : GaussianCDF.cdf y-GaussianCDF.cdf x =
      ∫ t in x..y, GaussianCDF.density t := by
    rw [GaussianCDF.cdf_integral,GaussianCDF.cdf_integral]
    linarith
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := y) (f := GaussianCDF.density) (C := (1 : ℝ)) (by
      intro t _
      rw [Real.norm_eq_abs,abs_of_nonneg (GaussianCDF.density_positive t).le]
      exact GaussianCDF.density_le_one t)
  rw [he]
  simpa only [Real.norm_eq_abs,one_mul] using hb

/-- Tiny arguments need no Taylor series and no unchecked approximation. -/
def nearOrigin (x : ℚ) : GaussianBounds.Point where
  x := x
  lower := 1/2-|x|
  upper := 1/2+|x|
  sound := by
    have h := abs_le.mp (cdf_lipschitz 0 (x : ℝ))
    have hz : GaussianCDF.cdf 0 = 1/2 := by
      simp only [GaussianCDF.cdf_integral,intervalIntegral.integral_same,add_zero]
    rw [hz,sub_zero] at h
    push_cast
    constructor <;> linarith

end Stochastic.GaussianEnclosure
