-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative
@[expose] public section
namespace Stochastic.Speculative

/-- Every admitted plan needs at most 128 complete entropy words. This is
proved from its actual native fuel/resource contract before any source read. -/
theorem Plan.words_le_128 {M : Nat} (plan : Plan M) : plan.words≤128 := by
  have fuelBound := plan.fuel_limit
  unfold Plan.words
  omega

end Stochastic.Speculative
