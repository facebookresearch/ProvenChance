-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.BitWordRefinement
public import Stochastic.Sampling.IEEEFloatLib

@[expose] public section

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

/-! Fixed-budget IEEE samplers in the same composable, buffered bit language
as the entropy-optimal round-down sampler. Their full output laws equal
FloatLib's IEEE rounding pushforwards. -/

namespace Stochastic.IEEEBitSamplers

def down : BitProgram Float 1074 := (BitProgram.read 1074).map fun bits =>
  Numeric.IEEEUnit.native (IEEEUniform.downCode (BitVec.ofFnLE bits).toFin)

def nearest : BitProgram Float 1075 := (BitProgram.read 1075).map fun bits =>
  Numeric.IEEEUnit.native (IEEEUniform.nearestCode (BitVec.ofFnLE bits).toFin)

theorem fromWords_down (source : EntropyVector.Words 17) :
    BitProgram.fromWords down (by decide : 1074 ≤ 17*64) source = (IEEEUniform.down source,1074) := by
  rw [BitProgram.fromWords,down,BitProgram.run_map,BitProgram.run_read]
  rfl

theorem fromWords_nearest (source : EntropyVector.Words 17) :
    BitProgram.fromWords nearest (by decide : 1075 ≤ 17*64) source = (IEEEUniform.nearest source,1075) := by
  rw [BitProgram.fromWords,nearest,BitProgram.run_map,BitProgram.run_read]
  rfl

theorem down_zero_bits : (IEEEUniform.down (fun _ : Fin 17 => (0 : UInt64))).toBits = 0 := by
  rw [IEEEUniform.down_bits,EntropyBits.ticket_zero]
  with_unfolding_all decide

theorem nearest_zero_bits : (IEEEUniform.nearest (fun _ : Fin 17 => (0 : UInt64))).toBits = 0 := by
  rw [IEEEUniform.nearest_bits,EntropyBits.ticket_zero]
  with_unfolding_all decide

theorem down_program_law : (BitProgram.program down).law =
    (EntropyVector.seedProgram 17).law.map IEEEUniform.down := by
  have h := BitProgram.word_value_law down (by decide : 1074 ≤ 17*64)
  simpa only [fromWords_down] using h.symm

theorem nearest_program_law : (BitProgram.program nearest).law =
    (EntropyVector.seedProgram 17).law.map IEEEUniform.nearest := by
  have h := BitProgram.word_value_law nearest (by decide : 1075 ≤ 17*64)
  simpa only [fromWords_nearest] using h.symm

theorem down_ieee_law : (BitProgram.program down).law.toMeasure =
    Probability.uniformUnit.measure.map (IEEEUniform.ieeeRounded .down) := by
  rw [down_program_law]
  exact IEEEUniform.down_ieee_law

theorem nearest_ieee_law : (BitProgram.program nearest).law.toMeasure =
    Probability.uniformUnit.measure.map (IEEEUniform.ieeeRounded .nearest) := by
  rw [nearest_program_law]
  exact IEEEUniform.nearest_ieee_law

end Stochastic.IEEEBitSamplers
