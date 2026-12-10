-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEESigned.Rounding
@[expose] public section
set_option exponentiation.threshold 4096
namespace Stochastic.Numeric.IEEESigned
open FloatLib.Floats.Formats.BinaryInterchange

/-- Every strict interior signed cell returns the actual nearest-even encoding. -/
theorem nearest_interior (i : Code) (x : ℝ) (hp : 0 < i.val)
    (hl : (midpoint i.val : ℝ) < x) (hu : x < (midpoint (i.val+1) : ℝ)) :
    native i = IEEEPositive.ieeeRounded .nearest x := by
  by_cases hi : i.val < half
  · have hm : i.val+1 ≤ half := by omega
    have hh := midpoint_monotone hm
    rw [zero_boundary] at hh
    have hx : x < 0 := hu.trans_le (by exact_mod_cast hh)
    have hn : 0 < -x := neg_pos.mpr hx
    have hnupper : -x < IEEEPositive.cellMidpoint (magnitude i) := by
      rw [negative_midpoint i hi hp] at hl
      push_cast at hl
      have hnext : (positiveValue ((magnitude i).val+1) : ℝ) =
          IEEEPositive.nextValue (magnitude i) := by
        simp only [positiveValue,IEEEPositive.nextValue]
        push_cast
        rfl
      rw [hnext] at hl
      rw [IEEEPositive.midpoint_average]
      linarith
    have hnlower : 0 < (magnitude i).val →
        (IEEEPositive.lowerMidpoint (magnitude i) : ℝ) < -x := by
      intro _
      rw [negative_next_midpoint i hi,Rat.cast_neg] at hu
      linarith
    have hr := IEEEPositive.nearest_roundAt_interior (magnitude i) (-x) hn hnlower hnupper
    apply native_eq_ieeeRounded i x hx.ne
    · calc
        Model.roundAt FloatFormat.binary64 x .nearest =
            -Model.roundAt FloatFormat.binary64 (-x) .nearest := by
          simp
        _ = -(IEEEPositive.value (magnitude i) : ℝ) := congrArg Neg.neg hr
        _ = (value i.val : ℝ) := by rw [value_magnitude,ite_eq_left hi,Rat.cast_neg]
    · exact iff_of_true hi hx
  · have hpi : half ≤ i.val := not_lt.mp hi
    have hh := midpoint_monotone hpi
    rw [zero_boundary] at hh
    have hx : 0 < x := lt_of_le_of_lt (by exact_mod_cast hh) hl
    have hplower : 0 < (magnitude i).val →
        (IEEEPositive.lowerMidpoint (magnitude i) : ℝ) < x := by
      intro hm
      have hp' : half < i.val := by
        simp only [magnitude,hi,↓reduceIte] at hm
        omega
      rw [positive_midpoint i hp'] at hl
      exact hl
    have hpupper : x < IEEEPositive.cellMidpoint (magnitude i) := by
      rwa [positive_next_midpoint i hpi] at hu
    have hr := IEEEPositive.nearest_roundAt_interior (magnitude i) x hx hplower hpupper
    apply native_eq_ieeeRounded i x hx.ne'
    · rw [value_magnitude,ite_eq_right hi]
      exact hr
    · exact iff_of_false hi (not_lt.mpr hx.le)

end Stochastic.Numeric.IEEESigned
