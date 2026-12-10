-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic
@[expose] public section

namespace Stochastic.AffineQuadraticTrigonometric

theorem cotangent_lower {x : ℝ} (positive : 0 < x) (small : x ≤ Real.pi / 3) :
    1 / (2 * x) ≤ Real.cos x / Real.sin x := by
  have below_pi : x < Real.pi := by linarith [Real.pi_pos]
  have sine_positive := Real.sin_pos_of_pos_of_lt_pi positive below_pi
  have sine_bound := Real.sin_le positive.le
  have cosine_bound : (1 / 2 : ℝ) ≤ Real.cos x := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi positive.le (by linarith [Real.pi_pos]) small
  calc
    1 / (2 * x) = (1 / 2 : ℝ) / x := by ring
    _ ≤ (1 / 2 : ℝ) / Real.sin x :=
      div_le_div_of_nonneg_left (by norm_num) sine_positive sine_bound
    _ ≤ Real.cos x / Real.sin x := div_le_div_of_nonneg_right cosine_bound sine_positive.le

theorem exponential_denominator_ne_zero {x : ℝ} (positive : 0 < x) (small : x ≤ Real.pi / 3) :
    1 - Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  have sine_positive : 0 < Real.sin (2 * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  intro zero
  have imaginary := congrArg Complex.im zero
  simp only [Complex.sub_im, Complex.one_im, Complex.zero_im,
    Complex.exp_ofReal_mul_I_im] at imaginary
  linarith

theorem negative_exponential_denominator_ne_zero {x : ℝ}
    (positive : 0 < x) (small : x ≤ Real.pi / 3) :
    1 - Complex.exp (((-(2 * x) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  have sine_positive : 0 < Real.sin (2 * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  intro zero
  have imaginary := congrArg Complex.im zero
  simp only [Complex.sub_im, Complex.one_im, Complex.zero_im,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg] at imaginary
  linarith

/-- Pairing the two nonzero Fourier frequencies leaves an exact real
cotangent factor times the imaginary unit. -/
theorem paired_exponentials {x : ℝ} (positive : 0 < x) (small : x ≤ Real.pi / 3) :
    1 / (1 - Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I)) -
      1 / (1 - Complex.exp (((-(2 * x) : ℝ) : ℂ) * Complex.I)) =
        Complex.I * ((Real.cos x / Real.sin x : ℝ) : ℂ) := by
  have sine_positive := Real.sin_pos_of_pos_of_lt_pi positive (by linarith [Real.pi_pos])
  have sine_nonzero : (Real.sin x : ℂ) ≠ 0 := by exact_mod_cast sine_positive.ne'
  have denominator_positive := exponential_denominator_ne_zero positive small
  have denominator_negative := negative_exponential_denominator_ne_zero positive small
  simp only [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Real.cos_two_mul, Real.sin_two_mul] at denominator_positive denominator_negative ⊢
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one,
    Complex.ofReal_div] at denominator_positive denominator_negative ⊢
  rw [← mul_div_assoc, div_sub_div 1 1 denominator_positive denominator_negative,
    div_eq_div_iff (mul_ne_zero denominator_positive denominator_negative) sine_nonzero]
  have trigonometry : (Real.sin x : ℂ) ^ 2 + (Real.cos x : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq x
  ring_nf
  rw [Complex.I_pow_three]
  linear_combination (4 * Complex.I * (Real.cos x : ℂ) * (1 - (Real.cos x : ℂ)^2)) * trigonometry

end Stochastic.AffineQuadraticTrigonometric
