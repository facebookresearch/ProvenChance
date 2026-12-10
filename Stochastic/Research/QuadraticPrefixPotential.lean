-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Research.QuadraticFourierPotential
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod
open scoped BigOperators
variable (p : Nat) [Fact p.Prime]

theorem path_complex (k : Nat) :
    (AffineQuadraticCharacter.path p k : ℂ) = character p (k : ZMod p) := by
  rw [AffineQuadraticCharacter.path, AffineQuadraticCharacter.character, character_apply]
  norm_cast

/-- The Fourier antiderivative reproduces every actual finite character prefix,
including prefixes longer than one complete period. -/
theorem potential_prefix (odd : p ≠ 2) (k : Nat) :
    potential p (k : ZMod p) - potential p 0 =
      (CyclicMax.prefixSum (AffineQuadraticCharacter.path p) k : ℂ) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, sub_self, CyclicMax.prefixSum, RademacherMenshov.blockSum,
      Finset.range_zero, Finset.sum_empty, Complex.ofReal_zero]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, CyclicMax.prefixSum_succ, Complex.ofReal_add]
    calc
      potential p ((k : ZMod p) + 1) - potential p 0 =
          (potential p ((k : ZMod p) + 1) - potential p (k : ZMod p)) +
            (potential p (k : ZMod p) - potential p 0) := by ring
      _ = character p (k : ZMod p) +
          (CyclicMax.prefixSum (AffineQuadraticCharacter.path p) k : ℂ) := by
        rw [potential_step p odd, ih]
      _ = (CyclicMax.prefixSum (AffineQuadraticCharacter.path p) k : ℂ) +
          (AffineQuadraticCharacter.path p k : ℂ) := by
        rw [path_complex]
        exact add_comm _ _

noncomputable def realPotential (x : ZMod p) : ℝ := (potential p x).re

theorem realPotential_prefix (odd : p ≠ 2) (k : Nat) :
    realPotential p (k : ZMod p) - realPotential p 0 =
      CyclicMax.prefixSum (AffineQuadraticCharacter.path p) k := by
  have projected := congrArg Complex.re (potential_prefix p odd k)
  simpa only [realPotential, Complex.sub_re, Complex.ofReal_re] using projected

theorem realPotential_sum : (∑ x : ZMod p, realPotential p x) = 0 := by
  have projected := congrArg Complex.re (potential_sum p)
  simpa only [realPotential, Complex.re_sum, Complex.zero_re] using projected

theorem realPotential_imaginary (odd : p ≠ 2) (x : ZMod p) : (potential p x).im = 0 := by
  have each (y : ZMod p) : (potential p y).im = (potential p 0).im := by
    have projected := congrArg Complex.im (potential_prefix p odd y.val)
    rw [ZMod.natCast_zmod_val] at projected
    simp only [Complex.sub_im, Complex.ofReal_im] at projected
    linarith
  have total := congrArg Complex.im (potential_sum p)
  simp only [Complex.im_sum, Complex.zero_im] at total
  rw [Finset.sum_congr rfl (fun y _ => each y)] at total
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at total
  have nonzero : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [each x]
  exact (mul_eq_zero.mp total).resolve_left nonzero

end Stochastic.AffineQuadraticGauss
