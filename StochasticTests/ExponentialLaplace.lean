-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.Sampler
public import Stochastic.Sampling.Laplace.Sampler
public import StochasticTests.GaussianSampler
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ExponentialLaplaceFixture
open BoundedIEEESampler

def zeros : EntropyVector.Words 4 := fun _ => 0

theorem zero_ticket : EntropyBits.ticket 256 (by decide) zeros = ⟨0,by positivity⟩ :=
  EntropyBits.ticket_zero 256 (by decide)

theorem zero_rejected (cfg : Config) (htail : 0 < cfg.tailBudget) : nativeOutput cfg zeros = none := by
  unfold nativeOutput wordsOutput
  rw [zero_ticket]
  have he : ticketOutput cfg (⟨0,by positivity⟩ : Fin (2^256)) = none := by
    unfold ticketOutput PartialCDFSearch.gatedOutput
    have ht : ¬cfg.tailBudget ≤ (0 : ℚ)/(2^256 : ℚ) := by
      simp only [zero_div]
      exact not_le_of_gt htail
    simp only [Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat,ht,false_and,↓reduceIte]
  rw [he,Option.map_none]

theorem exponential_zero_rejected : ExponentialQuantile.nativeOutput zeros = none :=
  zero_rejected _ (by unfold ExponentialQuantile.config ExponentialEnclosure.tailBudget; positivity)

theorem laplace_zero_rejected : LaplaceQuantile.nativeOutput zeros = none :=
  zero_rejected _ (by unfold LaplaceQuantile.config ExponentialEnclosure.tailBudget; positivity)

theorem exponential_zero_bits : (ExponentialQuantile.totalOutput zeros).toBits = 0 := by
  change (PartialRoundLaw.complete fallback (ExponentialQuantile.nativeOutput zeros)).toBits = 0
  rw [exponential_zero_rejected]
  with_unfolding_all decide

theorem laplace_zero_bits : (LaplaceQuantile.totalOutput zeros).toBits = 0 := by
  change (PartialRoundLaw.complete fallback (LaplaceQuantile.nativeOutput zeros)).toBits = 0
  rw [laplace_zero_rejected]
  with_unfolding_all decide

def orderedWords : EntropyVector.Words 4 := GaussianSamplerFixture.orderedWords

theorem ordered_ticket : (EntropyBits.ticket 256 (by decide) orderedWords).val =
    25108406941546723056364004793593481054836439088298861789185 :=
  GaussianSamplerFixture.ordered_ticket

end Stochastic.ExponentialLaplaceFixture
