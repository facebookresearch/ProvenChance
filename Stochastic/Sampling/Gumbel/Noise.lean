-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Clock
public import Stochastic.Analysis.LogRelativeError
@[expose] public section
namespace Stochastic.GumbelMidpoint
open FloatLib.Floats.Formats.BinaryInterchange

def noise (code : Code) : Float := -(CorrectLogFloat.log (clock code))

noncomputable def idealNoise (code : Code) : ℝ :=
  -Real.log (-Real.log (Numeric.IEEE.real (point code)))

theorem clock_positive (code : Code) : 0<Numeric.IEEE.real (clock code) :=
  lt_of_lt_of_le (by positivity) (clock_lower code)

theorem second_log_bound (code : Code) : |Real.log (Numeric.IEEE.real (clock code))|≤34 := by
  have lower := Real.log_le_log (by positivity : (0 : ℝ)<1/2^34) (clock_lower code)
  rw [one_div,Real.log_inv,Real.log_pow] at lower
  have two : Real.log 2≤1 := by
    simpa only [show (2 : ℝ)-1=1 from by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
  have upper := Real.log_le_sub_one_of_pos (clock_positive code)
  exact abs_le.mpr ⟨by norm_num only [Nat.cast_ofNat] at lower; linarith,
    by linarith [clock_upper code]⟩

theorem second_log_finite (code : Code) : (CorrectLogFloat.log (clock code)).isFinite=true :=
  CorrectLogFloat.log_finite (clock code) (clock_finite code) (clock_positive code)
    ((second_log_bound code).trans_lt ((by norm_num : (34 : ℝ)<100).trans GumbelNumeric.log_range))

theorem noise_finite (code : Code) : (noise code).isFinite=true :=
  native_neg_finite _ (second_log_finite code)

theorem noise_error (code : Code) :
    |Numeric.IEEE.real (noise code)-idealNoise code|≤(40 : ℝ)/2^53 := by
  have positive : 0< -Real.log (Numeric.IEEE.real (point code)) :=
    lt_of_lt_of_le (by positivity) (ideal_clock_lower code)
  have relative := LogRelativeTransport.bound (Numeric.IEEE.real (clock code))
    (-Real.log (Numeric.IEEE.real (point code))) ((2 : ℝ)/2^53) positive (by positivity)
    (by norm_num) (clock_relative_error code)
  have rounded := CorrectLogFloat.log_error (clock code) (clock_finite code) (clock_positive code)
    ((second_log_bound code).trans_lt ((by norm_num : (34 : ℝ)<100).trans GumbelNumeric.log_range))
  rw [GumbelNumeric.unit_roundoff] at rounded
  have triangle := abs_sub_le (Numeric.IEEE.real (CorrectLogFloat.log (clock code)))
    (Real.log (Numeric.IEEE.real (clock code)))
    (Real.log (-Real.log (Numeric.IEEE.real (point code))))
  have bound := second_log_bound code
  have underflow := GumbelNumeric.underflow_small
  rw [noise,idealNoise,native_neg_real _ (second_log_finite code),neg_sub_neg,abs_sub_comm]
  norm_num at relative rounded triangle bound underflow ⊢
  linarith

theorem noise_bound (code : Code) : |Numeric.IEEE.real (noise code)|≤35 := by
  have rounded := CorrectLogFloat.log_error (clock code) (clock_finite code) (clock_positive code)
    ((second_log_bound code).trans_lt ((by norm_num : (34 : ℝ)<100).trans GumbelNumeric.log_range))
  rw [GumbelNumeric.unit_roundoff] at rounded
  have bound := second_log_bound code
  have underflow := GumbelNumeric.underflow_small
  have triangle := abs_sub_le (Numeric.IEEE.real (CorrectLogFloat.log (clock code)))
    (Real.log (Numeric.IEEE.real (clock code))) 0
  simp only [sub_zero] at triangle
  rw [noise,native_neg_real _ (second_log_finite code),abs_neg]
  norm_num at rounded bound underflow triangle ⊢
  linarith

end Stochastic.GumbelMidpoint
