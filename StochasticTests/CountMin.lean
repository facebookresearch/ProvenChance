-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sketch.CountMinSource
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
namespace Stochastic.CountMin.Fixture

def entries : List Update := [(0,3),(1,2),(2,7),(3,0),(8,11),(9,5),(0,4)]

def source : EntropyVector.Words 1 := fun _ => 0

def batchSource : EntropyVector.Words (3*1) := fun i =>
  (#v[0,18446744073709551615,81985529216486895] : Vector UInt64 3)[i.val]

theorem source_query_checked : query (build 3 source entries) 2 = 12 := by
  with_unfolding_all decide

theorem source_bins_checked : (build 3 source entries).bins = #v[11,7,0,0,0,0,2,12] := by
  with_unfolding_all decide

theorem saturated_query_checked : query (build 3 (fun _ => 18446744073709551615) entries) 2 = 32 := by
  with_unfolding_all decide

theorem minimum_checked : minimumQuery (by decide : 0 < 3) (buildRows 3 3 batchSource entries) 2 = 9 := by
  with_unfolding_all decide

theorem frequency_checked : frequency 2 entries = 7 := by decide

theorem mean_noise_checked :
    (∫ words, excess 3 2 entries words ∂(EntropyVector.seedProgram 1).law.toMeasure) = 25/8 := by
  rw [excess_integral 3 (by decide)]
  norm_num [entries,mass,frequency]

theorem deterministic_underestimate_impossible (words : EntropyVector.Words 1) :
    7 ≤ query (build 3 words entries) 2 := by
  simpa only [frequency_checked] using no_underestimate 3 words entries 2

end Stochastic.CountMin.Fixture
