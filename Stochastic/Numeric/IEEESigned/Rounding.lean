-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEESigned.Grid
@[expose] public section
set_option exponentiation.threshold 4096
namespace Stochastic.Numeric.IEEEPositive
open FloatLib.Floats.Formats.BinaryInterchange

theorem midpoint_average (code : Code) :
    cellMidpoint code = ((value code : ℝ)+nextValue code)/2 := by
  rw [cellMidpoint,grid_value,grid_next]
  ring

theorem nearest_roundAt_interior (code : Code) (x : ℝ) (hx : 0 < x)
    (hlower : 0 < code.val → (lowerMidpoint code : ℝ) < x)
    (hupper : x < cellMidpoint code) :
    Model.roundAt FloatFormat.binary64 x .nearest = (value code : ℝ) := by
  by_cases hv : (value code : ℝ) ≤ x
  · exact roundAt_nearest_lower code x hx hv hupper
  · have hp : 0 < code.val := by
      by_contra hn
      have hz : code.val = 0 := by omega
      have hzv : value code = 0 := by simp [value,ticks,IEEEUnit.ticks,hz]
      rw [hzv,Rat.cast_zero] at hv
      exact hv hx.le
    have hl := hlower hp
    rw [← midpoint_predecessor code hp] at hl
    have hu : x < nextValue (predecessor code) := by
      rw [nextValue_predecessor code hp]
      exact lt_of_not_ge hv
    rw [roundAt_nearest_upper (predecessor code) x hx hl hu,nextValue_predecessor code hp]

end Stochastic.Numeric.IEEEPositive

namespace Stochastic.Numeric.IEEESigned
open FloatLib.Floats.Formats.BinaryInterchange

theorem positive_next_midpoint (i : Code) (hi : half ≤ i.val) :
    (midpoint (i.val+1) : ℝ) = IEEEPositive.cellMidpoint (magnitude i) := by
  have hn : ¬i.val < half := not_lt.mpr hi
  have hns : ¬i.val+1 < half := by omega
  have he : i.val+1-half = (i.val-half)+1 := by omega
  rw [IEEEPositive.midpoint_average]
  simp only [midpoint,Nat.add_sub_cancel,value,hn,hns,↓reduceIte,he]
  simp only [positiveValue,IEEEPositive.value,IEEEPositive.nextValue,magnitude,hn,↓reduceIte]
  push_cast
  rfl

theorem negative_next_midpoint (i : Code) (hi : i.val < half) :
    midpoint (i.val+1) = -IEEEPositive.lowerMidpoint (magnitude i) := by
  by_cases hs : i.val+1 < half
  · have he : half-1-(i.val+1) = (half-1-i.val)-1 := by omega
    simp only [midpoint,Nat.add_sub_cancel,value,hs,↓reduceIte,he,
      IEEEPositive.lowerMidpoint,IEEEPositive.predecessor,IEEEPositive.value,positiveValue,
      magnitude,hi,↓reduceIte]
    ring
  · have hh : i.val+1 = half := by omega
    have hm : half-1-i.val = 0 := by omega
    rw [hh,zero_boundary]
    simp only [IEEEPositive.lowerMidpoint,IEEEPositive.predecessor,IEEEPositive.value,
      magnitude,hi,↓reduceIte,hm,Nat.zero_sub,IEEEPositive.ticks,IEEEUnit.ticks]
    norm_num

theorem fields_signBit (i : Code) : Model.signBit (fields i) = decide (i.val < half) := by
  dsimp only [fields]
  split_ifs with hi
  · rw [Model.signBit_neg]
    have hfmt : FloatFormat.binary64.supportsSignedZero = true := by decide
    simp only [hfmt,↓reduceIte,IEEEPositive.fields,Model.signBit_ofFields,Bool.not_false,
      decide_eq_true hi]
  · simp only [IEEEPositive.fields,Model.signBit_ofFields,decide_eq_false hi]

theorem fields_value (i : Code) : Model.toReal (fields i) = (value i.val : ℝ) := by
  rw [← native_model]
  exact native_real i

theorem native_as_fields (i : Code) :
    native i = Float.ofModel (Model.toFloatModel (fields i)) := by
  with_unfolding_all
    unfold native fields
    split_ifs <;> rfl

theorem native_eq_ieeeRounded (i : Code) (x : ℝ) (hx : x ≠ 0)
    (hround : Model.roundAt FloatFormat.binary64 x .nearest = (value i.val : ℝ))
    (hsign : (i.val < half) ↔ x < 0) :
    native i = IEEEPositive.ieeeRounded .nearest x := by
  have hr := Model.roundReal_roundsTo (fmt := FloatFormat.binary64) .nearest hx
  have hmax : |Model.roundAt FloatFormat.binary64 x .nearest| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hround,value_magnitude]
    split_ifs
    · rw [Rat.cast_neg,abs_neg,abs_of_nonneg
        (by exact_mod_cast IEEEPositive.value_nonnegative (magnitude i))]
      exact IEEEPositive.value_le_max (magnitude i)
    · rw [abs_of_nonneg (by exact_mod_cast IEEEPositive.value_nonnegative (magnitude i))]
      exact IEEEPositive.value_le_max (magnitude i)
  have hf := hr.finite hmax
  have hm : fields i = Model.roundReal FloatFormat.binary64 .nearest x := by
    apply Model.eq_of_toReal_eq (fields_finite i) hf.1
    · rw [fields_value,hf.2,hround]
    · intro _
      rw [fields_signBit,hr.signBit (by decide)]
      simp only [hsign]
  rw [native_as_fields,hm]
  rfl

end Stochastic.Numeric.IEEESigned
