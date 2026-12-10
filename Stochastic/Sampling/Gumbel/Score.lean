-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.Binary64.AdditionRange
@[expose] public section
namespace Stochastic.GumbelMidpoint
open FloatLib.Floats.Formats.BinaryInterchange

def score (value : Float) (code : Code) : Float := value+noise code

def scoreError (value : Float) : ℚ := (|Numeric.IEEE.observed value|+75)/2^53

theorem score_error_real (value : Float) : (scoreError value : ℝ)=
    (|Numeric.IEEE.real value|+75)/2^53 := by
  rw [scoreError]
  push_cast
  rw [Numeric.IEEE.observed_cast]

theorem score_finite (value : Float) (finite : value.isFinite=true)
    (bounded : |Numeric.IEEE.real value|≤1024) (code : Code) : (score value code).isFinite=true := by
  apply Numeric.IEEE.finite_add finite (noise_finite code)
  exact (abs_add_le _ _).trans ((add_le_add bounded (noise_bound code)).trans
    ((by norm_num : (1024 : ℝ)+35≤2048).trans GumbelNumeric.addition_range))

theorem score_error (value : Float) (finite : value.isFinite=true)
    (bounded : |Numeric.IEEE.real value|≤1024) (code : Code) :
    |Numeric.IEEE.real (score value code)-(Numeric.IEEE.real value+idealNoise code)|≤
      (scoreError value : ℝ) := by
  have rounded := Numeric.IEEE.add_roundoff finite (noise_finite code) (score_finite value finite bounded code)
  rw [GumbelNumeric.unit_roundoff] at rounded
  have addition := abs_add_le (Numeric.IEEE.real value) (Numeric.IEEE.real (noise code))
  have noise_range := noise_bound code
  have noise_error := noise_error code
  have triangle := abs_sub_le (Numeric.IEEE.real (score value code))
    (Numeric.IEEE.real value+Numeric.IEEE.real (noise code))
    (Numeric.IEEE.real value+idealNoise code)
  simp only [add_sub_add_left_eq_sub] at triangle
  rw [score_error_real]
  change |Numeric.IEEE.real (value+noise code)-(Numeric.IEEE.real value+idealNoise code)|≤_
  change |Numeric.IEEE.real (value+noise code)-(Numeric.IEEE.real value+idealNoise code)|≤
    |Numeric.IEEE.real (value+noise code)-(Numeric.IEEE.real value+Numeric.IEEE.real (noise code))|+
      |Numeric.IEEE.real (noise code)-idealNoise code| at triangle
  norm_num at rounded addition noise_range noise_error triangle ⊢
  linarith

end Stochastic.GumbelMidpoint
