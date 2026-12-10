-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.CorrectLog
@[expose] public section
namespace Stochastic.GumbelNumeric
open FloatLib.Floats.Formats.BinaryInterchange

theorem unit_roundoff : Model.unitRoundoffAt FloatFormat.binary64=(1 : ℝ)/2^53 := by
  rw [Model.unitRoundoffAt_eq]
  norm_num [FloatFormat.binary64]

theorem underflow_small : Model.underflowErrorAt FloatFormat.binary64≤(1 : ℝ)/2^100 := by
  have h := Model.underflowErrorAt_le_zpow FloatFormat.binary64 (e := -100) (by decide)
  norm_num at h ⊢
  exact h

theorem log_range : (100 : ℝ)<
    (Model.Transcendentals.Certified.overflowThreshold FloatFormat.binary64 : ℝ) := by
  rw [Model.Transcendentals.Certified.overflowThreshold,
    FloatLib.Numerics.Dyadic.cast_toRat,FloatLib.Numerics.Dyadic.toReal_mk_false]
  rw [show FloatFormat.binary64.fracWidth=52 from rfl,
    show FloatFormat.binary64.maxNormalExponent=1023 from by decide]
  simp only [show (52 : Nat)+2=54 from rfl,
    show (1023 : ℤ)-(52 : Nat)-1=970 from by decide]
  have coefficient : (1 : ℝ)≤((2^54-1 : Nat) : ℝ) := by norm_num
  have power : (128 : ℝ)≤(2 : ℝ)^(970 : ℤ) := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ)≤2) (show (7 : ℤ)≤970 by decide)
    norm_num only [show (2 : ℝ)^(7 : ℤ)=128 from by norm_num] at h
    exact h
  have lower : (128 : ℝ)≤((2^54-1 : Nat) : ℝ)*(2 : ℝ)^(970 : ℤ) :=
    power.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right coefficient (by positivity : (0 : ℝ)≤2^(970 : ℤ)))
  exact (by norm_num : (100 : ℝ)<128).trans_le lower

end Stochastic.GumbelNumeric
