-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.LogRange
public import Stochastic.Numeric.Binary64.Constants
@[expose] public section
namespace Stochastic.GumbelMidpoint
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.ExecFloat

theorem native_neg_real (x : Float) (finite : x.isFinite=true) : Numeric.IEEE.real (-x)=-Numeric.IEEE.real x := by
  rw [CorrectLogFloat.real_binary (-x),CorrectLogFloat.real_binary x,Binary.toReal_ofFloat_neg]
  unfold Binary.toReal
  rw [Binary.toModel_neg,Model.toReal_neg _ (by
    change Binary.isFinite (Binary.ofFloat x : FloatLib.Floats.Binary64)=true
    rwa [Binary.isFinite_ofFloat])]

theorem native_neg_finite (x : Float) (finite : x.isFinite=true) : (-x).isFinite=true := by
  rw [← Binary.isFinite_ofFloat]
  apply Binary.isFinite_ofFloat_neg
  rwa [Binary.isFinite_ofFloat]

def clock (code : Code) : Float := -(CorrectLogFloat.log (point code))

theorem clock_finite (code : Code) : (clock code).isFinite=true := by
  apply native_neg_finite
  exact CorrectLogFloat.log_finite (point code) (point_finite code) (point_positive code)
    ((first_log_bound code).trans_lt ((by norm_num : (33 : ℝ)<100).trans GumbelNumeric.log_range))

theorem clock_error (code : Code) :
    |Numeric.IEEE.real (clock code)-(-Real.log (Numeric.IEEE.real (point code)))|≤
      (1 : ℝ)/2^53*(-Real.log (Numeric.IEEE.real (point code)))+(1 : ℝ)/2^100 := by
  have error := CorrectLogFloat.log_error (point code) (point_finite code) (point_positive code)
    ((first_log_bound code).trans_lt ((by norm_num : (33 : ℝ)<100).trans GumbelNumeric.log_range))
  have negative : Real.log (Numeric.IEEE.real (point code))≤0 := by
    simpa only [Real.log_one] using Real.log_le_log (point_positive code) (point_less_one code).le
  have finite := CorrectLogFloat.log_finite (point code) (point_finite code) (point_positive code)
    ((first_log_bound code).trans_lt ((by norm_num : (33 : ℝ)<100).trans GumbelNumeric.log_range))
  rw [clock,native_neg_real _ finite,neg_sub_neg,abs_sub_comm]
  rw [GumbelNumeric.unit_roundoff,abs_of_nonpos negative] at error
  exact error.trans (add_le_add_right GumbelNumeric.underflow_small _)

theorem clock_relative_error (code : Code) :
    |Numeric.IEEE.real (clock code)-(-Real.log (Numeric.IEEE.real (point code)))|≤
      (2 : ℝ)/2^53*(-Real.log (Numeric.IEEE.real (point code))) := by
  have error := clock_error code
  have lower := ideal_clock_lower code
  norm_num at error lower ⊢
  linarith

theorem clock_lower (code : Code) : (1 : ℝ)/2^34≤Numeric.IEEE.real (clock code) := by
  have error := (abs_le.mp (clock_relative_error code)).1
  have lower := ideal_clock_lower code
  norm_num at error lower ⊢
  linarith

theorem clock_upper (code : Code) : Numeric.IEEE.real (clock code)≤34 := by
  have error := (abs_le.mp (clock_relative_error code)).2
  have upper := ideal_clock_upper code
  norm_num at error ⊢
  linarith

end Stochastic.GumbelMidpoint
