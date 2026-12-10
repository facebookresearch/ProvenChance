-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.IEEEGrid53Word
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
namespace Stochastic.IEEEGrid53.Fixture

def inputs : Vector UInt64 6 :=
  #v[0,2047,2048,18446744073709551615,81985529216486895,9223372036854775808]
def expected : Vector UInt64 6 :=
  #v[0,0,4368491638549381120,4607182418800017407,4571774117729713280,4602678819172646912]
def source (i : Fin 6) : EntropyVector.Words 1 := fun _ => inputs[i.val]

theorem bits_checked (i : Fin 6) : (nativeWord (source i)).toBits = expected[i.val] := by
  rw [nativeWord_eq_sample,sample_bits,← wordTicket_eq]
  fin_cases i <;> with_unfolding_all decide

theorem endpoint_value : Numeric.IEEE.observed (nativeWord (source 3)) =
    ((2 : ℚ)^53-1)/2^53 := by
  rw [nativeWord_value]
  norm_num [source,inputs]

end Stochastic.IEEEGrid53.Fixture
