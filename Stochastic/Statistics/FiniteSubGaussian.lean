-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Expectation
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Explicit even moments for finite executable sub-Gaussian programs.
Exponential comparison and the elementary bound n! ≤ n^n give the rational
constant 2*(6*m)^m. No coefficient comparison of moment-generating functions
is assumed. -/

namespace Stochastic.FiniteSubGaussian

open MeasureTheory ProbabilityTheory
open scoped NNReal

set_option maxHeartbeats 2000000

theorem even_power_exp (x : ℝ) (m : Nat) :
    x^(2*m) ≤ (Nat.factorial (2*m) : ℝ)*(Real.exp x+Real.exp (-x)) := by
  have hfact : (0 : ℝ) < (Nat.factorial (2*m) : ℝ) := by positivity
  have h := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) (2*m))
  have he : Real.exp |x| ≤ Real.exp x+Real.exp (-x) := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-x)]
    · rw [abs_of_neg (lt_of_not_ge hx)]
      linarith [Real.exp_pos x]
  have hp : |x|^(2*m) = x^(2*m) := by simp only [pow_mul,sq_abs]
  rw [hp] at h
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left he hfact.le])

theorem moment_from_mgf_positive {Ω : Type*} (p : Program Ω) (X : Ω → ℝ)
    (variance : ℝ) (hvariance : 0 < variance) (m : Nat) (hm : 0 < m)
    (hmgf : ∀ t : ℝ, p.expect (fun value => Real.exp (t*X value)) ≤ Real.exp (variance*t^2/2)) :
    p.expect (fun value => X value^(2*m)) ≤ 2*(6*(m : ℝ))^m*variance^m := by
  let t := Real.sqrt (2*(m : ℝ)/variance)
  have hmReal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have htsq : t^2 = 2*(m : ℝ)/variance := Real.sq_sqrt (by positivity)
  have htv : t^2*variance = 2*(m : ℝ) := by
    rw [htsq]
    field_simp [hvariance.ne']
  have htExponent : variance*t^2/2 = (m : ℝ) := by nlinarith [htv]
  have hpoint (value : Ω) :
      t^(2*m)*X value^(2*m) ≤
        (Nat.factorial (2*m) : ℝ)*(Real.exp (t*X value)+Real.exp ((-t)*X value)) := by
    simpa only [mul_pow,neg_mul] using even_power_exp (t*X value) m
  have h := p.expect_mono hpoint
  rw [Program.expect_mul,Program.expect_mul,Program.expect_add] at h
  have hplus := hmgf t
  have hminus := hmgf (-t)
  rw [neg_sq] at hminus
  rw [htExponent] at hplus hminus
  have hfactor : (Nat.factorial (2*m) : ℝ) ≤ (2*(m : ℝ))^(2*m) := by
    exact_mod_cast Nat.factorial_le_pow (2*m)
  have hexp : Real.exp (m : ℝ) ≤ (3 : ℝ)^m := by
    calc
      _ = (Real.exp 1)^m := by simpa only [mul_one] using Real.exp_nat_mul 1 m
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le m
  have hsource : t^(2*m)*p.expect (fun value => X value^(2*m)) ≤
      (2*(m : ℝ))^(2*m)*(2*(3 : ℝ)^m) := by
    calc
      _ ≤ (Nat.factorial (2*m) : ℝ)*(p.expect (fun value => Real.exp (t*X value))+
          p.expect (fun value => Real.exp ((-t)*X value))) := h
      _ ≤ (Nat.factorial (2*m) : ℝ)*(2*Real.exp (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul hfactor (mul_le_mul_of_nonneg_left hexp (by norm_num))
        (by positivity) (by positivity)
  have htPower : t^(2*m)*variance^m = (2*(m : ℝ))^m := by
    rw [pow_mul,← mul_pow,htv]
  have hproduct : (6*(m : ℝ))^m*(2*(m : ℝ))^m = (2*(m : ℝ))^(2*m)*(3 : ℝ)^m := by
    calc
      _ = ((6*(m : ℝ))*(2*(m : ℝ)))^m := (mul_pow _ _ _).symm
      _ = ((2*(m : ℝ))^2*3)^m := by congr 1; ring
      _ = _ := by rw [mul_pow,pow_mul]
  have htarget : t^(2*m)*(2*(6*(m : ℝ))^m*variance^m) =
      (2*(m : ℝ))^(2*m)*(2*(3 : ℝ)^m) := by
    calc
      _ = 2*(6*(m : ℝ))^m*(t^(2*m)*variance^m) := by ring
      _ = _ := by rw [htPower]; nlinarith [hproduct]
  apply le_of_mul_le_mul_left (a := t^(2*m)) _ (by positivity)
  rw [htarget]
  exact hsource

theorem even_moment {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : Program Ω) (X : Ω → ℝ) (variance : ℝ≥0)
    (hX : HasSubgaussianMGF X variance p.law.toMeasure) (m : Nat) (hm : 0 < m) :
    p.expect (fun value => X value^(2*m)) ≤ 2*(6*(m : ℝ))^m*(variance : ℝ)^m := by
  by_cases hv : variance = 0
  · rw [hv] at hX ⊢
    have hz := HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero hX
    have hf : (fun value => X value^(2*m)) =ᵐ[p.law.toMeasure] (fun _ => (0 : ℝ)) :=
      hz.mono (fun value h => by simp only [h,Pi.zero_apply,zero_pow (by omega : 2*m ≠ 0)])
    rw [Program.expect_eq_integral,integral_congr_ae hf,integral_zero]
    simp only [NNReal.coe_zero,zero_pow hm.ne',mul_zero]
    exact le_rfl
  · have hvariance : (0 : ℝ) < (variance : ℝ) :=
      lt_of_le_of_ne variance.2 (Ne.symm (NNReal.coe_ne_zero.mpr hv))
    apply moment_from_mgf_positive p X variance hvariance m hm
    intro t
    simpa only [Program.expect_eq_integral,mgf] using hX.mgf_le t

end Stochastic.FiniteSubGaussian
