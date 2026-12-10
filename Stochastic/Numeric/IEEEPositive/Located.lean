-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.IEEEPositive.Grid

@[expose] public section

/-! Canonical guard and sticky bits for every positive real in an adjacent
binary64 cell. These certificates use FloatLib's IEEE rounding definitions,
including the half-subnormal tie and changes of spacing at binade edges. -/

namespace Stochastic.Numeric.IEEEPositive

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Model Model.AlgebraicRounding

noncomputable def cellMidpoint (code : Code) : ℝ :=
  (value code : ℝ)+gridUnit code.val/2

theorem cellMidpoint_between (code : Code) :
    (value code : ℝ) < cellMidpoint code ∧ cellMidpoint code < nextValue code := by
  have hu := gridUnit_positive code.val
  rw [cellMidpoint,grid_value,grid_next]
  constructor <;> nlinarith

theorem scaled_cell (code : Code) (x : ℝ) (hx : 0 < x)
    (hlower : (value code : ℝ) ≤ x) (hupper : x < nextValue code) :
    scaledMantissa binaryRadix (fexpOf FloatFormat.binary64) x = x/gridUnit code.val := by
  rw [scaledMantissa_eq_div,cexp_cell code x hx hlower hupper]
  rfl

theorem located_exact (code : Code) (hx : 0 < (value code : ℝ)) :
    Located FloatFormat.binary64 (value code) (gridMantissa code.val)
      (gridExponent code.val) false false := by
  have hupper := (cellMidpoint_between code).1.trans (cellMidpoint_between code).2
  refine ⟨cexp_cell code _ hx le_rfl hupper,?_⟩
  change InbetweenInt (gridMantissa code.val : ℤ)
    (scaledMantissa binaryRadix (fexpOf FloatFormat.binary64) (value code)) .exact
  apply Inbetween.exact
  rw [scaled_cell code _ hx le_rfl hupper,grid_value]
  push_cast
  exact mul_div_cancel_right₀ _ (gridUnit_positive code.val).ne'

theorem located_inexact (code : Code) (x : ℝ) (hx : 0 < x)
    (hlower : (value code : ℝ) < x) (hupper : x < nextValue code) :
    Located FloatFormat.binary64 x (gridMantissa code.val) (gridExponent code.val)
      (cmp (x/gridUnit code.val) ((gridMantissa code.val : ℝ)+1/2) != .lt)
      (cmp (x/gridUnit code.val) ((gridMantissa code.val : ℝ)+1/2) != .eq) := by
  refine ⟨cexp_cell code x hx hlower.le hupper,?_⟩
  rw [scaled_cell code x hx hlower.le hupper]
  apply inbetweenInt_of_cmp_half
  · rw [lt_div_iff₀ (gridUnit_positive code.val)]
    rwa [grid_value] at hlower
  · rw [div_lt_iff₀ (gridUnit_positive code.val)]
    rwa [grid_next] at hupper

theorem roundAt_down_cell (code : Code) (x : ℝ) (hx : 0 < x)
    (hlower : (value code : ℝ) ≤ x) (hupper : x < nextValue code) :
    roundAt FloatFormat.binary64 x .down = (value code : ℝ) := by
  by_cases he : x = (value code : ℝ)
  · subst x
    rw [(located_exact code hx).roundAt_eq .down]
    simp [IEEERoundingMode.magnitudeRounding,MagnitudeRounding.increment,grid_value,gridUnit]
  · have hstrict := lt_of_le_of_ne hlower (Ne.symm he)
    rw [(located_inexact code x hx hstrict hupper).roundAt_eq .down]
    simp [IEEERoundingMode.magnitudeRounding,MagnitudeRounding.increment,grid_value,gridUnit]

theorem cmp_cell_midpoint (code : Code) (x : ℝ) :
    cmp (x/gridUnit code.val) ((gridMantissa code.val : ℝ)+1/2) =
      cmp x (cellMidpoint code) := by
  have hu := gridUnit_positive code.val
  have hmid : ((gridMantissa code.val : ℝ)+1/2)*gridUnit code.val = cellMidpoint code := by
    rw [cellMidpoint,grid_value]
    ring
  cases ho : cmp x (cellMidpoint code) with
  | lt =>
    apply (cmp_eq_lt_iff _ _).mpr
    rw [div_lt_iff₀ hu,hmid]
    exact (cmp_eq_lt_iff _ _).mp ho
  | eq =>
    apply (cmp_eq_eq_iff _ _).mpr
    rw [div_eq_iff hu.ne',hmid]
    exact (cmp_eq_eq_iff _ _).mp ho
  | gt =>
    apply (cmp_eq_gt_iff _ _).mpr
    rw [lt_div_iff₀ hu,hmid]
    exact (cmp_eq_gt_iff _ _).mp ho

theorem roundAt_nearest_lower (code : Code) (x : ℝ) (hx : 0 < x)
    (hlower : (value code : ℝ) ≤ x) (hupper : x < cellMidpoint code) :
    roundAt FloatFormat.binary64 x .nearest = (value code : ℝ) := by
  by_cases he : x = (value code : ℝ)
  · subst x
    rw [(located_exact code hx).roundAt_eq .nearest]
    simp [IEEERoundingMode.magnitudeRounding,MagnitudeRounding.increment,grid_value,gridUnit]
  · have hstrict := lt_of_le_of_ne hlower (Ne.symm he)
    rw [(located_inexact code x hx hstrict
      (hupper.trans (cellMidpoint_between code).2)).roundAt_eq .nearest,cmp_cell_midpoint,
      hupper.cmp_eq_lt]
    simp [IEEERoundingMode.magnitudeRounding,MagnitudeRounding.increment,
      grid_value,gridUnit]

theorem roundAt_nearest_upper (code : Code) (x : ℝ) (hx : 0 < x)
    (hlower : cellMidpoint code < x) (hupper : x < nextValue code) :
    roundAt FloatFormat.binary64 x .nearest = nextValue code := by
  rw [(located_inexact code x hx ((cellMidpoint_between code).1.trans hlower)
    hupper).roundAt_eq .nearest,cmp_cell_midpoint,hlower.cmp_eq_gt]
  simp [IEEERoundingMode.magnitudeRounding,
    MagnitudeRounding.increment,grid_next,gridUnit]

theorem roundAt_nearest_tie (code : Code) (hx : 0 < cellMidpoint code) :
    roundAt FloatFormat.binary64 (cellMidpoint code) .nearest =
      if gridMantissa code.val%2 = 1 then nextValue code else (value code : ℝ) := by
  rw [(located_inexact code _ hx (cellMidpoint_between code).1
    (cellMidpoint_between code).2).roundAt_eq .nearest,cmp_cell_midpoint,cmp_self_eq_eq]
  simp [IEEERoundingMode.magnitudeRounding,MagnitudeRounding.increment,
    grid_value,grid_next,gridUnit]

end Stochastic.Numeric.IEEEPositive
