-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
public import Mathlib.Tactic
@[expose] public section

namespace Stochastic.AffineQuadraticGauss
open ZMod MulChar AddChar

variable (p : Nat) [Fact p.Prime]

noncomputable def character : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

noncomputable def gauss : ℂ := gaussSum (character p) stdAddChar

theorem character_apply (x : ZMod p) :
    character p x = (quadraticChar (ZMod p) x : ℂ) := rfl

theorem character_quadratic : (character p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)

theorem character_nontrivial (odd : p ≠ 2) : character p ≠ 1 := by
  have characteristic : ringChar (ZMod p) ≠ 2 := by simpa only [ringChar_zmod_n] using odd
  obtain ⟨x, value⟩ := quadraticChar_exists_neg_one' characteristic
  intro trivial
  have equal := congrArg (fun c : MulChar (ZMod p) ℂ => c x) trivial
  rw [character_apply, value] at equal
  norm_num at equal

theorem gauss_square (odd : p ≠ 2) : gauss p ^ 2 = character p (-1) * (p : ℂ) := by
  unfold gauss
  rw [gaussSum_sq (character_nontrivial p odd) (character_quadratic p)
    (isPrimitive_stdAddChar p), ZMod.card]

theorem gauss_square_odd (three_mod_four : p % 4 = 3) : gauss p ^ 2 = -(p : ℂ) := by
  have odd : p ≠ 2 := by omega
  unfold gauss
  rw [gaussSum_sq (character_nontrivial p odd) (character_quadratic p)
    (isPrimitive_stdAddChar p), character_apply,
    quadraticChar_neg_one (by simpa only [ringChar_zmod_n] using odd), ZMod.card,
    χ₄_nat_three_mod_four three_mod_four]
  norm_num

theorem gauss_norm_square (three_mod_four : p % 4 = 3) :
    ‖gauss p‖ ^ 2 = (p : ℝ) := by
  have norm_square := congrArg norm (gauss_square_odd p three_mod_four)
  simpa only [norm_pow, norm_neg, Complex.norm_natCast] using norm_square

theorem gauss_norm (three_mod_four : p % 4 = 3) : ‖gauss p‖ = Real.sqrt p := by
  calc
    ‖gauss p‖ = Real.sqrt (‖gauss p‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ = Real.sqrt p := by rw [gauss_norm_square p three_mod_four]

theorem gauss_real_zero (three_mod_four : p % 4 = 3) : (gauss p).re = 0 := by
  have square := gauss_square_odd p three_mod_four
  have real_square := congrArg Complex.re square
  have imaginary_square := congrArg Complex.im square
  simp only [pow_two, Complex.mul_re, Complex.neg_re, Complex.natCast_re] at real_square
  simp only [pow_two, Complex.mul_im, Complex.neg_im, Complex.natCast_im] at imaginary_square
  have positive : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have imaginary_nonzero : (gauss p).im ≠ 0 := by
    intro zero
    rw [zero] at real_square
    nlinarith [sq_nonneg (gauss p).re]
  have product : (gauss p).re * (gauss p).im = 0 := by nlinarith
  exact (mul_eq_zero.mp product).resolve_right imaginary_nonzero

end Stochastic.AffineQuadraticGauss
