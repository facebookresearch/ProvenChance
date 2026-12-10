-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.TailThreshold
@[expose] public section
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace Stochastic.WatermarkRepeatedContext
open Numeric

def probabilityCapCode : IEEEUnit.Code := ⟨1003*IEEEUnit.significands,by
  norm_num [IEEEUnit.oneCode,IEEEUnit.significands]⟩

theorem probabilityCapValue : IEEEUnit.value probabilityCapCode = (1/2^20 : ℚ) := by
  norm_num [IEEEUnit.value,IEEEUnit.ticks,probabilityCapCode,IEEEUnit.significands]

/-- The actual rational Gamma evaluator certifies the integer-shape tail cap;
this constant is subsequently propagated through the actual upward rounder. -/
theorem gamma64_cap : WatermarkThreshold.cap 63 ≤ (1/2^20 : ℚ) := by
  with_unfolding_all decide

theorem native_cap (words : Fin 64 → WatermarkScore.Word)
    (hs : (128 : ℚ) ≤ WatermarkPValue.score words) :
    IEEE.observed (WatermarkThreshold.native (n := 63) ⟨by decide⟩ words) ≤ (1/2^20 : ℚ) := by
  have hq : WatermarkThreshold.rational (n := 63) ⟨by decide⟩ words ≤ (1/2^20 : ℚ) := by
    unfold WatermarkThreshold.rational
    dsimp only
    have ht : WatermarkThreshold.threshold 63 ≤ WatermarkPValue.score words := by
      have he : WatermarkThreshold.threshold 63 = (128 : ℚ) := by
        norm_num [WatermarkThreshold.threshold]
      rw [he]
      exact hs
    rw [ite_eq_left ht]
    exact (min_le_right _ _).trans gamma64_cap
  rw [← probabilityCapValue] at hq ⊢
  exact UnitFloatUp.bounded (WatermarkThreshold.input (n := 63) ⟨by decide⟩ words) probabilityCapCode hq

end Stochastic.WatermarkRepeatedContext
