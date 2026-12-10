-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEEPositive.Located
@[expose] public section
namespace Stochastic.Numeric.IEEEPositive
open FloatLib.Floats.Formats.BinaryInterchange
noncomputable abbrev ieeeRounded := Stochastic.IEEEUniform.ieeeRounded
theorem native_eq_ieeeRounded (mode : Model.IEEERoundingMode) (code : Code) (x : ℝ)
    (hx : 0 < x) (hround : Model.roundAt FloatFormat.binary64 x mode = (value code : ℝ)) :
    native code = ieeeRounded mode x := by
  have hr := Model.roundReal_roundsTo (fmt := FloatFormat.binary64) mode hx.ne'
  have hnonneg : 0 ≤ (value code : ℝ) := by exact_mod_cast value_nonnegative code
  have hmax : |Model.roundAt FloatFormat.binary64 x mode| ≤
      Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
    rw [hround,abs_of_nonneg hnonneg]
    exact value_le_max code
  have hfinite := hr.finite hmax
  have hmodel : fields (code.val/significands) (code.val%significands) =
      Model.roundReal FloatFormat.binary64 mode x := by
    apply Model.eq_of_toReal_eq (fields_finite _ _ (exponent_bound code) (fraction_bound code))
      hfinite.1
    · rw [fields_real code,hfinite.2,hround]
    · intro _
      rw [fields,Model.signBit_ofFields,hr.signBit (by decide),decide_eq_false (not_lt_of_ge hx.le)]
  rw [native,nativeFields,hmodel]
  rfl


def predecessor (code : Code) : Code := ⟨code.val-1,by have := code.isLt; omega⟩

def lowerMidpoint (code : Code) : ℚ := (value (predecessor code)+value code)/2

theorem nextValue_predecessor (code : Code) (hpos : 0 < code.val) :
    nextValue (predecessor code) = (value code : ℝ) := by
  simp only [nextValue,value,predecessor]
  rw [Nat.sub_add_cancel hpos]
  push_cast
  rfl

theorem midpoint_predecessor (code : Code) (hpos : 0 < code.val) :
    cellMidpoint (predecessor code) = (lowerMidpoint code : ℝ) := by
  have hm := gridUnit_positive (predecessor code).val
  rw [cellMidpoint,grid_value,lowerMidpoint]
  have hn := nextValue_predecessor code hpos
  rw [grid_next] at hn
  push_cast
  rw [grid_value (predecessor code)]
  linarith

/-- Strict interior cells avoid the measure-zero nearest-even tie set. -/
theorem nearest_interior (code : Code) (x : ℝ) (hx : 0 < x)
    (hlower : 0 < code.val → (lowerMidpoint code : ℝ) < x)
    (hupper : x < cellMidpoint code) :
    native code = ieeeRounded .nearest x := by
  apply native_eq_ieeeRounded .nearest code x hx
  by_cases hvalue : (value code : ℝ) ≤ x
  · exact roundAt_nearest_lower code x hx hvalue hupper
  · have hpos : 0 < code.val := by
      by_contra hn
      have hz : code.val = 0 := by omega
      have hv : value code = 0 := by simp [value,ticks,IEEEUnit.ticks,hz]
      rw [hv,Rat.cast_zero] at hvalue
      exact hvalue hx.le
    have hl := hlower hpos
    rw [← midpoint_predecessor code hpos] at hl
    have hu : x < nextValue (predecessor code) := by
      rw [nextValue_predecessor code hpos]
      exact lt_of_not_ge hvalue
    rw [roundAt_nearest_upper (predecessor code) x hx hl hu,nextValue_predecessor code hpos]

end Stochastic.Numeric.IEEEPositive
