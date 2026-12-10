-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEESigned.Interior
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.Numeric.IEEEOverflow
open FloatLib.Floats.Formats.BinaryInterchange

def lastFinite : IEEEPositive.Code := ⟨IEEEPositive.lastCode,Nat.lt_succ_self _⟩

def boundary : ℚ :=
  (IEEESigned.positiveValue IEEEPositive.lastCode+
    IEEESigned.positiveValue (IEEEPositive.lastCode+1))/2

theorem boundary_real : (boundary : ℝ) = IEEEPositive.cellMidpoint lastFinite := by
  rw [IEEEPositive.midpoint_average]
  unfold boundary IEEESigned.positiveValue IEEEPositive.value IEEEPositive.nextValue lastFinite
  push_cast
  rfl

theorem max_fields :
    IEEEPositive.fields (lastFinite.val/IEEEPositive.significands)
      (lastFinite.val%IEEEPositive.significands) = Model.posMaxFinite FloatFormat.binary64 := by
  with_unfolding_all decide

theorem max_real : Model.toReal (Model.posMaxFinite FloatFormat.binary64) =
    (IEEEPositive.value lastFinite : ℝ) := by
  rw [← max_fields,IEEEPositive.fields_real]

theorem boundary_positive : (0 : ℝ) < boundary := by
  rw [boundary_real]
  exact lt_of_le_of_lt (by exact_mod_cast IEEEPositive.value_nonnegative lastFinite)
    (IEEEPositive.cellMidpoint_between lastFinite).1

theorem next_gt_max : Model.toReal (Model.posMaxFinite FloatFormat.binary64) <
    IEEEPositive.nextValue lastFinite := by
  rw [max_real]
  exact (IEEEPositive.cellMidpoint_between lastFinite).1.trans
    (IEEEPositive.cellMidpoint_between lastFinite).2

theorem roundAt_above (x : ℝ) (hx : (boundary : ℝ) < x) :
    Model.toReal (Model.posMaxFinite FloatFormat.binary64) <
      Model.roundAt FloatFormat.binary64 x .nearest := by
  have hx0 : 0 < x := boundary_positive.trans hx
  have hxmid : IEEEPositive.cellMidpoint lastFinite < x := by rwa [boundary_real] at hx
  by_cases hupper : x < IEEEPositive.nextValue lastFinite
  · rw [IEEEPositive.roundAt_nearest_upper lastFinite x hx0 hxmid hupper]
    exact next_gt_max
  · let z : ℝ := (IEEEPositive.cellMidpoint lastFinite+IEEEPositive.nextValue lastFinite)/2
    have hbetween := IEEEPositive.cellMidpoint_between lastFinite
    have hzmid : IEEEPositive.cellMidpoint lastFinite < z := by dsimp [z]; linarith
    have hzupper : z < IEEEPositive.nextValue lastFinite := by dsimp [z]; linarith
    have hz0 : 0 < z := by
      have hb : 0 < IEEEPositive.cellMidpoint lastFinite := by
        simpa only [boundary_real] using boundary_positive
      exact hb.trans hzmid
    have hzx : z ≤ x := hzupper.le.trans (not_lt.mp hupper)
    have hmono := Model.roundAt_mono FloatFormat.binary64 hzx .nearest
    rw [IEEEPositive.roundAt_nearest_upper lastFinite z hz0 hzmid hzupper] at hmono
    exact next_gt_max.trans_le hmono

theorem roundAt_absolute_above (x : ℝ) (hx : (boundary : ℝ) < x) :
    Model.toReal (Model.posMaxFinite FloatFormat.binary64) <
      |Model.roundAt FloatFormat.binary64 x .nearest| :=
  (roundAt_above x hx).trans_le (le_abs_self _)

def positiveInfinity : Float :=
  Float.ofModel (Model.toFloatModel (Model.posInf FloatFormat.binary64))

def negativeInfinity : Float :=
  Float.ofModel (Model.toFloatModel (Model.negInf FloatFormat.binary64))

theorem positive_no_nan : positiveInfinity.isNaN = false := by with_unfolding_all decide
theorem negative_no_nan : negativeInfinity.isNaN = false := by with_unfolding_all decide

theorem positive_bits : positiveInfinity.toBits = 9218868437227405312 := by
  with_unfolding_all decide

theorem negative_bits : negativeInfinity.toBits = 18442240474082181120 := by
  with_unfolding_all decide

theorem nearest_positive (x : ℝ) (hx : (boundary : ℝ) < x) :
    positiveInfinity = IEEEPositive.ieeeRounded .nearest x := by
  have hx0 : 0 < x := boundary_positive.trans hx
  have hsign : ¬ x < 0 := not_lt.mpr hx0.le
  have h := (Model.roundReal_roundsTo (fmt := FloatFormat.binary64) .nearest hx0.ne').overflow
    (roundAt_absolute_above x hx)
  have hm : Model.roundReal FloatFormat.binary64 .nearest x =
      Model.posInf FloatFormat.binary64 := by
    simpa [hsign,Model.IEEERoundingMode.overflowRoundsMagnitudeUp,
      Model.IEEERoundingMode.roundsAwayFromZero,Model.directedOverflow,
      Model.nativeOverflow_eq_signedInf_of_isIEEE FloatFormat.binary64 (by decide)] using h
  change Float.ofModel (Model.toFloatModel (Model.posInf FloatFormat.binary64)) =
    Float.ofModel (Model.toFloatModel (Model.roundReal FloatFormat.binary64 .nearest x))
  rw [hm]

theorem nearest_negative (x : ℝ) (hx : x < -(boundary : ℝ)) :
    negativeInfinity = IEEEPositive.ieeeRounded .nearest x := by
  have hx0 : x < 0 := hx.trans (neg_neg_of_pos boundary_positive)
  have hn : (boundary : ℝ) < -x := by linarith
  have habs : |Model.roundAt FloatFormat.binary64 x .nearest| =
      |Model.roundAt FloatFormat.binary64 (-x) .nearest| := by
    have he : Model.roundAt FloatFormat.binary64 x .nearest =
        -Model.roundAt FloatFormat.binary64 (-x) .nearest := by simp
    rw [he,abs_neg]
  have hb : Model.toReal (Model.posMaxFinite FloatFormat.binary64) <
      |Model.roundAt FloatFormat.binary64 x .nearest| := by
    rw [habs]
    exact roundAt_absolute_above (-x) hn
  have h := (Model.roundReal_roundsTo (fmt := FloatFormat.binary64) .nearest hx0.ne).overflow hb
  have hm : Model.roundReal FloatFormat.binary64 .nearest x =
      Model.negInf FloatFormat.binary64 := by
    simpa [hx0,Model.IEEERoundingMode.overflowRoundsMagnitudeUp,
      Model.IEEERoundingMode.roundsAwayFromZero,Model.directedOverflow,
      Model.nativeOverflow_eq_signedInf_of_isIEEE FloatFormat.binary64 (by decide)] using h
  change Float.ofModel (Model.toFloatModel (Model.negInf FloatFormat.binary64)) =
    Float.ofModel (Model.toFloatModel (Model.roundReal FloatFormat.binary64 .nearest x))
  rw [hm]

end Stochastic.Numeric.IEEEOverflow
