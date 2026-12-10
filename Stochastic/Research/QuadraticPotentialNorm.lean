-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.QuadraticPotentialBounds
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod
variable (p : Nat) [Fact p.Prime]

theorem smoothedPotential_norm {N : Nat} (positive : 0 < N)
    (three_mod_four : p % 4 = 3) (length : 3 * N ≤ p)
    (values : ∀ n : Nat, 1 ≤ n → n < N → quadraticChar (ZMod p) (n : ZMod p) = 1) :
    ‖smoothedPotential p N‖ =
      Real.sqrt p * cotangentSum p N / ((N : ℝ) * p) := by
  rw [smoothedPotential_cotangent p positive three_mod_four length values,
    norm_mul, norm_mul, norm_div, norm_inv, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast, gauss_norm p three_mod_four,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (cotangentSum_nonnegative p length)]
  have p_nonzero : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have N_nonzero : (N : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  field_simp

end Stochastic.AffineQuadraticGauss
