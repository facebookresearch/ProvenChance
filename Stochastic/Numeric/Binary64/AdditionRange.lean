-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Noise
@[expose] public section
namespace Stochastic.GumbelNumeric
open FloatLib.Floats.Formats.BinaryInterchange

theorem addition_range : (2048 : ℝ)≤Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
  rw [Model.toReal_posMaxFinite_of_eq FloatFormat.binary64
    (significand := 9007199254740991) (exponent := 971)
    (by with_unfolding_all decide) (by decide)]
  simp only [Nat.cast_ofNat]
  have coefficient : (1 : ℝ)≤9007199254740991 := by norm_num
  have power : (2048 : ℝ)≤(2 : ℝ)^(971 : ℤ) := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ)≤2) (show (11 : ℤ)≤971 by decide)
    norm_num only [show (2 : ℝ)^(11 : ℤ)=2048 from by norm_num] at h
    exact h
  exact power.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right coefficient (by positivity : (0 : ℝ)≤2^(971 : ℤ)))

end Stochastic.GumbelNumeric
