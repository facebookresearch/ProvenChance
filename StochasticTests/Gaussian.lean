-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Sampling.GaussianMapped
public import Stochastic.Sampling.GaussianFloat

@[expose] public section

namespace StochasticTests.Gaussian

open Stochastic
open scoped ENNReal

example : GaussianSeries.checkedPoint 0 2 = none := by decide +kernel
example : GaussianSeries.checkedPoint 12 (-1) = none := by decide

def smallTable : GaussianBlocks.Table 8 (1/2) :=
  GaussianBlocks.fromPoints 8 (1/2)
    #[GaussianBounds.origin.toPoint, GaussianSeries.point 12 1 (by norm_num) (by norm_num)]

example : GaussianBlocks.failureCount smallTable = 6 := by decide +kernel
example : GaussianBlocks.output smallTable (⟨4, by decide⟩ : Fin 8) = some (1/2) := by decide +kernel
example : GaussianBlocks.output smallTable (⟨3, by decide⟩ : Fin 8) = none := by decide +kernel

example : (GaussianBlocks.implementation 8 (by decide) (1/2) smallTable).law none = 3/4 := by
  rw [GaussianBlocks.failure_mass]
  norm_num [show GaussianBlocks.failureCount smallTable = 6 by decide +kernel]
  rw [show (6 : ENNReal) = 3*2 by norm_num, show (8 : ENNReal) = 4*2 by norm_num]
  exact ENNReal.mul_div_mul_right 3 4 (by norm_num) (by finiteness)

example : (GaussianBlocks.implementation UInt64.size (by decide) (1/128)
    (GaussianBlocks.empty UInt64.size (1/128))).law none = 1 := by
  rw [GaussianBlocks.failure_mass]
  norm_num [GaussianBlocks.failureCount, GaussianBlocks.empty, GaussianBlocks.lengthSum, UInt64.size]
  exact ENNReal.div_self (by norm_num) (by finiteness)

example (n : Nat) (hn : 0 < n) (r : ℚ) (table : GaussianBlocks.Table n r) :
    (GaussianBlocks.sampler n hn r table).program = GaussianBlocks.implementation n hn r table := rfl

example (profile : GaussianBlocks.CertifiedTable UInt64.size (1/128)) :
    (Sampler.standardNormal profile).program.law none ≤ ENNReal.ofReal profile.allowance :=
  GaussianBlocks.certified_failure_mass (by decide) profile

example : (GaussianBlocks.empty 1 (-1)).withFailureBudget 1 = none :=
  GaussianBlocks.negative_radius_rejected (-1) 1 _ (by norm_num)

example (n : Nat) (profile : GaussianBlocks.CertifiedTable n (-1)) : False := by
  have h := profile.radius_nonneg
  norm_num at h

end StochasticTests.Gaussian
