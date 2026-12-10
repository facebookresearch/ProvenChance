-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.GaussianCDF
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp

@[expose] public section

namespace Stochastic.GaussianBounds

open MeasureTheory
open Inclusion.IntervalDyadicReal
open scoped Topology

def coefficientLower : ℚ := 3989422804 / 10000000000
def coefficientUpper : ℚ := 3989422805 / 10000000000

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

/-- Outward-rounded rational enclosures of the Gaussian density. The dyadic
exponential evaluator has a proved Taylor remainder bound. Missing endpoints
give a conservative enclosure, never an unchecked transcendental value. -/
def densityBounds (x : ℚ) (precision : Nat) : ℚ × ℚ :=
  let interval := Inclusion.IntervalDyadicReal.exp
    (Inclusion.IntervalDyadicReal.rat (-x^2/2) precision) precision
  match interval.lb, interval.ub with
  | some lower, some upper =>
    (coefficientLower * max 0 lower.toRat, coefficientUpper * upper.toRat)
  | _, _ => (0, 1)

theorem density_bounds (x : ℚ) (precision : Nat) :
    ((densityBounds x precision).1 : ℝ) ≤ GaussianCDF.density x ∧
      GaussianCDF.density x ≤ ((densityBounds x precision).2 : ℝ) := by
  let interval := Inclusion.IntervalDyadicReal.exp
    (Inclusion.IntervalDyadicReal.rat (-x^2/2) precision) precision
  have h := Inclusion.IntervalDyadicReal.exp_mem
    (Inclusion.IntervalDyadicReal.ratCast_mem (-x^2/2) precision) precision
  rw [Inclusion.IntervalDyadicReal.mem_iff_mem_map, Inclusion.Interval.mem_map_iff] at h
  change (∀ lower, interval.lb = some lower → lower.toReal ≤ Real.exp ((-x^2/2 : ℚ) : ℝ)) ∧
    (∀ upper, interval.ub = some upper → Real.exp ((-x^2/2 : ℚ) : ℝ) ≤ upper.toReal) at h
  unfold densityBounds
  change let bounds : ℚ × ℚ := match interval.lb, interval.ub with
    | some lower, some upper =>
      (coefficientLower * max 0 lower.toRat, coefficientUpper * upper.toRat)
    | _, _ => (0, 1)
    ((bounds.1 : ℝ) ≤ GaussianCDF.density x ∧ GaussianCDF.density x ≤ (bounds.2 : ℝ))
  cases hl : interval.lb with
  | bot =>
    dsimp only
    simpa only [Rat.cast_zero, Rat.cast_one] using
      And.intro (GaussianCDF.density_positive x).le (GaussianCDF.density_le_one x)
  | coe lower =>
    cases hu : interval.ub with
    | top =>
      dsimp only
      simpa only [Rat.cast_zero, Rat.cast_one] using
        And.intro (GaussianCDF.density_positive x).le (GaussianCDF.density_le_one x)
    | coe upper =>
      dsimp only
      have hL := h.1 lower hl
      have hU := h.2 upper hu
      rw [Dyadic.toReal] at hL hU
      have he : Real.exp ((-x^2/2 : ℚ) : ℝ) = Real.exp (-((x : ℝ)^2)/2) := by
        push_cast
        rfl
      rw [he] at hL hU
      have hmax : (0 : ℝ) ≤ max 0 (lower.toRat : ℝ) := le_max_left _ _
      have hmaxU : max (0 : ℝ) (lower.toRat : ℝ) ≤ Real.exp (-((x : ℝ)^2)/2) :=
        max_le (Real.exp_pos _).le hL
      unfold GaussianCDF.density
      push_cast
      constructor
      · exact mul_le_mul coefficient_bounds.1 hmaxU hmax (by positivity)
      · exact mul_le_mul coefficient_bounds.2 hU (Real.exp_pos _).le
          (by norm_num [coefficientUpper])

/-- The real CDF is enclosed by lower and upper rational values. The proof is
erased when this record is executed; construction still requires a proof. -/
structure Point where
  x : ℚ
  lower : ℚ
  upper : ℚ
  sound : (lower : ℝ) ≤ GaussianCDF.cdf x ∧ GaussianCDF.cdf x ≤ (upper : ℝ)

structure PositivePoint extends Point where
  nonneg : 0 ≤ x

def origin : PositivePoint where
  x := 0
  lower := 1/2
  upper := 1/2
  nonneg := le_rfl
  sound := by simp [GaussianCDF.cdf_integral]

theorem rectangle_bounds (x h : ℚ) (hx : 0 ≤ x) (hh : 0 ≤ h) (precision : Nat) :
    ((h * (densityBounds (x+h) precision).1 : ℚ) : ℝ) ≤
      (∫ y in (x : ℝ)..((x+h : ℚ) : ℝ), GaussianCDF.density y) ∧
    (∫ y in (x : ℝ)..((x+h : ℚ) : ℝ), GaussianCDF.density y) ≤
      ((h * (densityBounds x precision).2 : ℚ) : ℝ) := by
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hhR : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hab : (x : ℝ) ≤ ((x+h : ℚ) : ℝ) := by push_cast; linarith
  have hi : IntervalIntegrable GaussianCDF.density volume (x : ℝ) ((x+h : ℚ) : ℝ) :=
    GaussianCDF.density_integrable.intervalIntegrable
  have hL := intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
    (fun y hy => (density_bounds (x+h) precision).1.trans
      (GaussianCDF.density_antitone (hxR.trans hy.1) hy.2))
  have hU := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
    (fun y hy => (GaussianCDF.density_antitone hxR hy.1).trans (density_bounds x precision).2)
  rw [intervalIntegral.integral_const] at hL hU
  push_cast at hL hU ⊢
  simpa only [smul_eq_mul, add_sub_cancel_left] using And.intro hL hU

def next (h : ℚ) (hh : 0 ≤ h) (precision : Nat) (point : PositivePoint) : PositivePoint where
  x := point.x + h
  lower := point.lower + h * (densityBounds (point.x+h) precision).1
  upper := point.upper + h * (densityBounds point.x precision).2
  nonneg := add_nonneg point.nonneg hh
  sound := by
    have hb := rectangle_bounds point.x h point.nonneg hh precision
    have he := intervalIntegral.integral_add_adjacent_intervals
      (GaussianCDF.density_integrable.intervalIntegrable (a := 0) (b := (point.x : ℝ)))
      (GaussianCDF.density_integrable.intervalIntegrable
        (a := (point.x : ℝ)) (b := ((point.x+h : ℚ) : ℝ)))
    have hp := point.sound
    simp only [GaussianCDF.cdf_integral] at hp
    rw [GaussianCDF.cdf_integral]
    push_cast at hb he ⊢
    constructor <;> linarith

def reflect (point : Point) : Point where
  x := -point.x
  lower := 1 - point.upper
  upper := 1 - point.lower
  sound := by
    have hp := point.sound
    push_cast
    rw [GaussianCDF.cdf_neg]
    constructor <;> linarith

/-- Linear work and bounded-precision transcendental evaluations construct
the whole table. Prefix integrals are accumulated once. -/
def grow (h : ℚ) (hh : 0 ≤ h) (precision : Nat) : Nat → PositivePoint × Array Point
  | 0 => (origin, #[origin.toPoint])
  | n+1 =>
    let (last, points) := grow h hh precision n
    let point := next h hh precision last
    (point, points.push point.toPoint)

def grid (h : ℚ) (hh : 0 ≤ h) (precision points : Nat) : Array Point :=
  let positive := (grow h hh precision points).2
  (positive.reverse.map reflect) ++ positive

end Stochastic.GaussianBounds
