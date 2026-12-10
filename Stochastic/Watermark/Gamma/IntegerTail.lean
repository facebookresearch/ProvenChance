-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
@[expose] public section

namespace Stochastic.IntegerGamma
open MeasureTheory Set
open scoped BigOperators

noncomputable def integralTerm (n : Nat) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, t^n*Real.exp (-t)

noncomputable def tailPolynomial (n : Nat) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), x^k/(Nat.factorial k : ℝ)

theorem integralTerm_zero (x : ℝ) : integralTerm 0 x = 1-Real.exp (-x) := by
  have derivative (t : ℝ) : HasDerivAt (fun y : ℝ => -Real.exp (-y)) (Real.exp (-t)) t := by
    simpa using! (((hasDerivAt_id t).neg.exp).neg)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => derivative t) ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 x)
  simpa only [integralTerm,pow_zero,one_mul,neg_zero,Real.exp_zero,neg_neg,sub_eq_add_neg,add_comm] using h

theorem integralTerm_succ (n : Nat) (x : ℝ) :
    integralTerm (n+1) x = (n+1 : ℝ)*integralTerm n x-x^(n+1)*Real.exp (-x) := by
  have derivative (t : ℝ) : HasDerivAt (fun y : ℝ => y^(n+1)*Real.exp (-y))
      ((n+1 : ℝ)*(t^n*Real.exp (-t))-t^(n+1)*Real.exp (-t)) t := by
    convert! ((hasDerivAt_id t).pow (n+1)).mul ((hasDerivAt_id t).neg.exp) using 1
    simp only [id_eq,Pi.neg_apply,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one]
    ring
  have left : IntervalIntegrable (fun t : ℝ => (n+1 : ℝ)*(t^n*Real.exp (-t))) volume 0 x :=
    (continuous_const.mul ((continuous_id.pow n).mul (Real.continuous_exp.comp continuous_neg))).intervalIntegrable 0 x
  have right : IntervalIntegrable (fun t : ℝ => t^(n+1)*Real.exp (-t)) volume 0 x :=
    ((continuous_id.pow (n+1)).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative t) (left.sub right)
  rw [intervalIntegral.integral_sub left right,intervalIntegral.integral_const_mul] at h
  simp only [zero_pow (Nat.succ_ne_zero n),zero_mul,sub_zero] at h
  unfold integralTerm
  linarith

theorem integralTerm_closed (n : Nat) (x : ℝ) :
    integralTerm n x = (Nat.factorial n : ℝ)*(1-Real.exp (-x)*tailPolynomial n x) := by
  induction n with
  | zero => simpa [tailPolynomial] using integralTerm_zero x
  | succ n ih =>
      rw [integralTerm_succ,ih]
      have polynomial : tailPolynomial (n+1) x =
          tailPolynomial n x+x^(n+1)/(Nat.factorial (n+1) : ℝ) := by
        unfold tailPolynomial
        rw [Finset.sum_range_succ]
      rw [polynomial]
      have positive : (Nat.factorial (n+1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
      field_simp
      rw [Nat.factorial_succ]
      push_cast
      ring

theorem gammaPDFReal_nat (n : Nat) (x : ℝ) (hx : 0 ≤ x) :
    ProbabilityTheory.gammaPDFReal ((n : ℝ)+1) 1 x =
      (x^n*Real.exp (-x))/(Nat.factorial n : ℝ) := by
  simp only [ProbabilityTheory.gammaPDFReal,ite_eq_left hx,Real.one_rpow,
    Real.Gamma_nat_eq_factorial,add_sub_cancel_right,Real.rpow_natCast,one_mul]
  ring

theorem gamma_cdf_integral (n : Nat) (x : ℝ) (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure ((n : ℝ)+1) 1) x =
      integralTerm n x/(Nat.factorial n : ℝ) := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  rw [ProbabilityTheory.cdf_gammaMeasure_eq_lintegral hn (by norm_num),
    lintegral_Iic_eq_lintegral_Iio_add_Icc _ hx,
    ProbabilityTheory.lintegral_gammaPDF_of_nonpos (le_refl 0),zero_add]
  have hpdf : ∫⁻ t in Icc 0 x, ProbabilityTheory.gammaPDF ((n : ℝ)+1) 1 t =
      ∫⁻ t in Icc 0 x, ENNReal.ofReal ((t^n*Real.exp (-t))/(Nat.factorial n : ℝ)) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [ProbabilityTheory.gammaPDF,gammaPDFReal_nat n t ht.1]
  rw [hpdf]
  have nonnegative : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 x),
      0 ≤ (t^n*Real.exp (-t))/(Nat.factorial n : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact div_nonneg (mul_nonneg (pow_nonneg ht.1 _) (Real.exp_pos _).le) (by positivity)
  have measurable : AEStronglyMeasurable
      (fun t : ℝ => (t^n*Real.exp (-t))/(Nat.factorial n : ℝ)) (volume.restrict (Icc 0 x)) :=
    (((continuous_id.pow n).mul (Real.continuous_exp.comp continuous_neg)).div_const _).aestronglyMeasurable
  rw [← integral_eq_lintegral_of_nonneg_ae nonnegative measurable,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_div]
  rfl

theorem gamma_cdf_closed (n : Nat) (x : ℝ) (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure ((n : ℝ)+1) 1) x =
      1-Real.exp (-x)*tailPolynomial n x := by
  rw [gamma_cdf_integral n x hx,integralTerm_closed]
  have h : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact mul_div_cancel_left₀ _ h

theorem gamma_tail_closed (n : Nat) (x : ℝ) (hx : 0 ≤ x) :
    (ProbabilityTheory.gammaMeasure ((n : ℝ)+1) 1).real (Ioi x) =
      Real.exp (-x)*tailPolynomial n x := by
  let := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
    (show 0 < (n : ℝ)+1 by positivity) (show (0 : ℝ) < 1 by norm_num)
  have h := gamma_cdf_closed n x hx
  rw [ProbabilityTheory.cdf_eq_real] at h
  rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,h]
  ring

end Stochastic.IntegerGamma
