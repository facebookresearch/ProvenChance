-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.AffineQuadraticSeed
@[expose] public section
namespace Stochastic.AffineQuadraticCharacter
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
theorem positive_zero_data : data 3 0=(1/2 : ℝ) := by
  norm_num [data,character_zero]
theorem positive_variance : variance 3=(1/6 : ℝ) := by
  rw [variance_eq 3 (by decide)]
  norm_num
end Stochastic.AffineQuadraticCharacter
