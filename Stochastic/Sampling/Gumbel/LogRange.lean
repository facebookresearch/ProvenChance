-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Midpoint
public import Stochastic.Numeric.CorrectLog
@[expose] public section
namespace Stochastic.GumbelMidpoint
open FloatLib.Floats.Formats.BinaryInterchange

theorem point_positive (code : Code) : 0<Numeric.IEEE.real (point code) :=
  lt_of_lt_of_le (by positivity) (point_lower code)

theorem point_less_one (code : Code) : Numeric.IEEE.real (point code)<1 :=
  lt_of_le_of_lt (point_upper code) (by norm_num)

theorem ideal_clock_lower (code : Code) : (1 : ℝ)/2^33≤-Real.log (Numeric.IEEE.real (point code)) := by
  have log_bound := Real.log_le_sub_one_of_pos (point_positive code)
  linarith [point_upper code]

theorem ideal_clock_upper (code : Code) : -Real.log (Numeric.IEEE.real (point code))≤33 := by
  have log_bound := Real.log_le_log (by positivity : (0 : ℝ)<1/2^33) (point_lower code)
  have two : Real.log 2≤1 := by
    simpa only [show (2 : ℝ)-1=1 from by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
  rw [one_div,Real.log_inv,Real.log_pow] at log_bound
  norm_num only [Nat.cast_ofNat] at log_bound
  linarith

theorem first_log_bound (code : Code) : |Real.log (Numeric.IEEE.real (point code))|≤33 := by
  have negative : Real.log (Numeric.IEEE.real (point code))≤0 := by
    simpa only [Real.log_one] using Real.log_le_log (point_positive code) (point_less_one code).le
  rw [abs_of_nonpos negative]
  exact ideal_clock_upper code

end Stochastic.GumbelMidpoint
