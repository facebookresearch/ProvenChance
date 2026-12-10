-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.AffineQuadraticUnbounded
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod AffineQuadraticFejer
open scoped BigOperators

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem positive_fejer_mass : (∑ x : ZMod 7, kernel 2 x) = 1 :=
  kernel_sum (by decide) (by decide)

theorem positive_gauss_variance : ‖gauss 7‖^2 = (7 : ℝ) :=
  gauss_norm_square 7 (by decide)

theorem positive_diagonal_coefficient :
    ZMod.dft (fun x : ZMod 7 => (kernel 2 x : ℂ)) 0 = 1 := by
  have coefficient := kernel_fourier_nat (p := 7) (N := 2) (n := 0)
    (by decide) (by decide) (by decide)
  norm_num at coefficient
  exact coefficient

noncomputable def counterexamplePrime : Nat :=
  Classical.choose (unbounded_normalized_affine_maximal 1 7)

theorem counterexamplePrime_prime : counterexamplePrime.Prime :=
  Classical.choose (Classical.choose_spec (unbounded_normalized_affine_maximal 1 7))

instance : Fact counterexamplePrime.Prime := ⟨counterexamplePrime_prime⟩

noncomputable def counterexampleRatio : ℝ :=
  AffineQuadraticCharacter.seedAverage counterexamplePrime /
    ((counterexamplePrime : ℝ) * AffineQuadraticCharacter.variance counterexamplePrime)

theorem positive_unbounded_ratio : 1 < counterexampleRatio := by
  have specification := Classical.choose_spec
    (Classical.choose_spec (unbounded_normalized_affine_maximal 1 7))
  exact specification.2.2

end Stochastic.AffineQuadraticGauss
