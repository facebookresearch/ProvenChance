-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.CDF
public import FloatLib.Numerics.Enclosure.Elementary.Proof
@[expose] public section

namespace Stochastic.ExponentialBounds
open FloatLib.Numerics.Enclosure

theorem cdf_le_input (x : ℝ) : ExponentialCDF.cdf x ≤ x := by
  unfold ExponentialCDF.cdf
  linarith [Real.add_one_le_exp (-x)]

theorem exp_neg_one_upper : Real.exp (-1) ≤ (3/8 : ℝ) := by
  have h := contains_expSmall (-1) 15 (by norm_num)
  have hb : (expSmall (-1) 15).hi ≤ (3/8 : ℚ) := by
    with_unfolding_all decide
  have hc : ((expSmall (-1) 15).hi : ℝ) ≤ (3/8 : ℝ) := by
    have hc := Rat.cast_le (K := ℝ).mpr hb
    with_unfolding_all
      simpa only [Rat.cast_div,Rat.cast_ofNat] using hc
  simpa only [Rat.cast_neg,Rat.cast_one] using h.2.trans hc

theorem rational_tail_budget : (3/8 : ℚ)^128 ≤ 1/2^140 := by
  with_unfolding_all decide

theorem exp_neg_128_upper : Real.exp (-128) ≤ (1/2^140 : ℝ) := by
  have hr : Real.exp (-128) = Real.exp (-1)^128 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hr]
  have hm : Real.exp (-1)^128 ≤ (3/8 : ℝ)^128 :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_upper _
  have hb : (3/8 : ℝ)^128 ≤ 1/2^140 := by
    have hc := Rat.cast_le (K := ℝ).mpr rational_tail_budget
    with_unfolding_all
      simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hc
  exact hm.trans hb

theorem upper_tail_128 : 1-ExponentialCDF.cdf 128 ≤ (1/2^140 : ℝ) := by
  simpa only [ExponentialCDF.cdf,sub_sub_cancel] using exp_neg_128_upper

end Stochastic.ExponentialBounds
