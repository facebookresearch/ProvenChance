-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gaussian.Distance
public import StochasticTests.GaussianFoundation
@[expose] public section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
namespace Stochastic.GaussianSamplerFixture
open GaussianQuantile

def zeros : EntropyVector.Words 4 := fun _ => 0

theorem zero_ticket : EntropyBits.ticket 256 (by decide) zeros = ⟨0,by positivity⟩ :=
  EntropyBits.ticket_zero 256 (by decide)

theorem zero_rejected : nativeOutput zeros = none := by
  unfold nativeOutput wordsOutput
  rw [zero_ticket]
  have he : ticketOutput (⟨0,by positivity⟩ : Fin (2^256)) = none := by
    unfold ticketOutput PartialCDFSearch.gatedOutput
    have ht : ¬GaussianEnclosure.tailBudget ≤ (0 : ℚ)/(2^256 : ℚ) := by
      change ¬(1/(2 : ℚ)^140 ≤ 0/(2 : ℚ)^256)
      simp only [zero_div]
      exact not_le_of_gt (by positivity)
    simp only [Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat,ht,false_and,↓reduceIte]
  rw [he,Option.map_none]

theorem zero_total_bits : (totalOutput zeros).toBits = 0 := by
  rw [totalOutput,zero_rejected]
  with_unfolding_all decide

theorem zero_total_finite : (totalOutput zeros).isFinite = true := totalOutput_finite zeros

def orderedWords : EntropyVector.Words 4 := fun i => UInt64.ofNat (i.val+1)

set_option maxHeartbeats 16000000 in
theorem ordered_ticket :
    (EntropyBits.ticket 256 (by decide) orderedWords).val =
      25108406941546723056364004793593481054836439088298861789185 := by
  with_unfolding_all decide

end Stochastic.GaussianSamplerFixture
