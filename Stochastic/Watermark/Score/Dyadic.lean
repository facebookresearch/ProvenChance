-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Score.LogPrecision
public import Stochastic.Numeric.UnitDyadicBounds
@[expose] public section

namespace Stochastic.WatermarkBoundedLogScore

def lower (word : WatermarkLogScore.Word) : ℚ :=
  max 0 (UnitDyadicBounds.down 128 (WatermarkLogScore.lower word))

theorem lower_nonnegative (word : WatermarkLogScore.Word) : 0 ≤ lower word := le_max_left _ _

theorem lower_le_log (word : WatermarkLogScore.Word) : lower word ≤ WatermarkLogScore.lower word :=
  max_le (WatermarkLogScore.lower_nonnegative word) (UnitDyadicBounds.down_le _ _)

theorem lower_sound (word : WatermarkLogScore.Word) :
    (lower word : ℝ) ≤ ExponentialCDF.quantile (WatermarkLogScore.uniform word) :=
  (Rat.cast_le (K := ℝ).mpr (lower_le_log word)).trans (WatermarkLogScore.lower_sound word)

def errorBound : ℚ := WatermarkLogScore.errorBound + 1/2^128

theorem lower_error (word : WatermarkLogScore.Word) :
    0 ≤ ExponentialCDF.quantile (WatermarkLogScore.uniform word)-(lower word : ℝ) ∧
      ExponentialCDF.quantile (WatermarkLogScore.uniform word)-(lower word : ℝ) ≤ (errorBound : ℝ) := by
  have hl := (WatermarkLogScore.lower_error word).2
  have hd := UnitDyadicBounds.down_error 128 (WatermarkLogScore.lower word)
  have hm := (le_max_right 0 (UnitDyadicBounds.down 128 (WatermarkLogScore.lower word)))
  have he : WatermarkLogScore.lower word - 1/2^128 ≤ lower word := hd.trans hm
  have hr := Rat.cast_le (K := ℝ).mpr he
  simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hr
  refine ⟨sub_nonneg.mpr (lower_sound word),?_⟩
  unfold errorBound
  push_cast
  linarith

end Stochastic.WatermarkBoundedLogScore
