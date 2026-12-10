-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEEOverflow
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.Numeric.IEEEFullGrid
open FloatLib.Floats.Formats.BinaryInterchange

def cells : Nat := IEEESigned.cells+2
abbrev Code := Fin cells

theorem cells_positive : 0 < cells := by unfold cells; omega
theorem cells_le_two_pow64 : cells ≤ 2^64 := by with_unfolding_all decide
theorem enough_search : cells-1 < 2^64 := by
  have h := cells_le_two_pow64
  have hp := cells_positive
  omega

/-- Internal boundaries include both IEEE overflow thresholds. The first
and last CDF entries use exact zero/one sentinels. -/
def boundary (i : Nat) : ℚ :=
  if i ≤ 1 then -IEEEOverflow.boundary else IEEESigned.midpoint (i-1)

def firstFinite : IEEESigned.Code := ⟨0,IEEESigned.cells_positive⟩

theorem first_magnitude : IEEESigned.magnitude firstFinite = IEEEOverflow.lastFinite := by
  with_unfolding_all decide

theorem first_finite_nearest (x : ℝ) (hl : -(IEEEOverflow.boundary : ℝ) < x)
    (hu : x < (IEEESigned.midpoint 1 : ℝ)) :
    IEEESigned.native firstFinite = IEEEPositive.ieeeRounded .nearest x := by
  have hi : firstFinite.val < IEEESigned.half := IEEESigned.half_positive
  have hm : 1 ≤ IEEESigned.half := by have h := IEEESigned.half_positive; omega
  have hh := IEEESigned.midpoint_monotone hm
  rw [IEEESigned.zero_boundary] at hh
  have hx : x < 0 := hu.trans_le (by exact_mod_cast hh)
  have hn : 0 < -x := neg_pos.mpr hx
  have hnupper : -x < IEEEPositive.cellMidpoint (IEEESigned.magnitude firstFinite) := by
    rw [first_magnitude,← IEEEOverflow.boundary_real]
    linarith
  have hnlower : 0 < (IEEESigned.magnitude firstFinite).val →
      (IEEEPositive.lowerMidpoint (IEEESigned.magnitude firstFinite) : ℝ) < -x := by
    intro _
    have hm' := IEEESigned.negative_next_midpoint firstFinite hi
    change IEEESigned.midpoint 1 = _ at hm'
    rw [hm',Rat.cast_neg] at hu
    linarith
  have hr := IEEEPositive.nearest_roundAt_interior
    (IEEESigned.magnitude firstFinite) (-x) hn hnlower hnupper
  apply IEEESigned.native_eq_ieeeRounded firstFinite x hx.ne
  · calc
      Model.roundAt FloatFormat.binary64 x .nearest =
          -Model.roundAt FloatFormat.binary64 (-x) .nearest := by simp
      _ = -(IEEEPositive.value (IEEESigned.magnitude firstFinite) : ℝ) := congrArg Neg.neg hr
      _ = (IEEESigned.value firstFinite.val : ℝ) := by
        rw [IEEESigned.value_magnitude,ite_eq_left hi,Rat.cast_neg]
  · exact iff_of_true hi hx

def lastFinite : IEEESigned.Code :=
  ⟨IEEESigned.cells-1,by have h := IEEESigned.cells_positive; omega⟩

theorem last_magnitude : IEEESigned.magnitude lastFinite = IEEEOverflow.lastFinite := by
  with_unfolding_all decide

theorem last_boundary : (IEEESigned.midpoint IEEESigned.cells : ℝ) =
    (IEEEOverflow.boundary : ℝ) := by
  have hi : IEEESigned.half ≤ lastFinite.val := by with_unfolding_all decide
  have h := IEEESigned.positive_next_midpoint lastFinite hi
  have he : lastFinite.val+1 = IEEESigned.cells := by
    have hp := IEEESigned.cells_positive
    simp only [lastFinite]
    omega
  rw [he,last_magnitude,← IEEEOverflow.boundary_real] at h
  exact h

def native (i : Code) : Float :=
  if h0 : i.val = 0 then IEEEOverflow.negativeInfinity else
  if hlast : i.val = cells-1 then IEEEOverflow.positiveInfinity else
  IEEESigned.native ⟨i.val-1,by
    have hi := i.isLt
    unfold cells at hi hlast
    omega⟩

theorem finite_no_nan (x : Float) (hx : x.isFinite = true) : x.isNaN = false := by
  unfold Float.isFinite Float.Model.isFinite at hx
  unfold Float.isNaN Float.Model.isNaN
  cases h : x.toModel.unpack <;>
    simp_all [Float.Model.UnpackedFloat.isFinite,Float.Model.UnpackedFloat.isNaN]

theorem native_no_nan (i : Code) : (native i).isNaN = false := by
  unfold native
  split_ifs
  · exact IEEEOverflow.negative_no_nan
  · exact IEEEOverflow.positive_no_nan
  · exact finite_no_nan _ (IEEESigned.native_finite _)

theorem rounds (i : Code) (x : ℝ)
    (hl : 0 < i.val → (boundary i.val : ℝ) < x)
    (hu : i.val+1 < cells → x < (boundary (i.val+1) : ℝ)) :
    native i = IEEEPositive.ieeeRounded .nearest x := by
  by_cases h0 : i.val = 0
  · rw [native,dite_eq_left h0]
    have hupper := hu (by rw [h0]; with_unfolding_all decide)
    simp only [h0,Nat.zero_add,boundary,le_refl,↓reduceIte,Rat.cast_neg] at hupper
    exact IEEEOverflow.nearest_negative x hupper
  by_cases hlast : i.val = cells-1
  · rw [native,dite_eq_right h0,dite_eq_left hlast]
    have hp : 0 < i.val := by omega
    have hlower := hl hp
    have he : i.val-1 = IEEESigned.cells := by
      have hn := IEEESigned.cells_positive
      unfold cells at hlast
      omega
    have hnot : ¬i.val ≤ 1 := by
      have hn := IEEESigned.cells_positive
      unfold cells at hlast
      omega
    simp only [boundary,hnot,↓reduceIte,he,last_boundary] at hlower
    exact IEEEOverflow.nearest_positive x hlower
  · rw [native,dite_eq_right h0,dite_eq_right hlast]
    let j : IEEESigned.Code := ⟨i.val-1,by
      have hi := i.isLt
      unfold cells at hi hlast
      omega⟩
    change IEEESigned.native j = IEEEPositive.ieeeRounded .nearest x
    have hival : 0 < i.val := by omega
    have hupperbound : i.val+1 < cells := by have hi := i.isLt; omega
    have hupper := hu hupperbound
    have hlower := hl hival
    have he : j.val+1 = i.val := by simp only [j]; omega
    have hu' : x < (IEEESigned.midpoint (j.val+1) : ℝ) := by
      have hnot : ¬i.val+1 ≤ 1 := by omega
      simpa only [boundary,hnot,↓reduceIte,Nat.add_sub_cancel,he] using hupper
    by_cases hj0 : j.val = 0
    · have hione : i.val = 1 := by omega
      have hj : j = firstFinite := Fin.ext hj0
      rw [hj]
      have hl' : -(IEEEOverflow.boundary : ℝ) < x := by
        simpa only [hione,boundary,le_refl,↓reduceIte,Rat.cast_neg] using hlower
      have hu'' : x < (IEEESigned.midpoint 1 : ℝ) := by simpa only [hj0] using hu'
      exact first_finite_nearest x hl' hu''
    · have hp : 0 < j.val := by omega
      have hnot : ¬i.val ≤ 1 := by simp only [j] at hp; omega
      have hl' : (IEEESigned.midpoint j.val : ℝ) < x := by
        simpa only [boundary,hnot,↓reduceIte] using hlower
      exact IEEESigned.nearest_interior j x hp hl' hu'

end Stochastic.Numeric.IEEEFullGrid
