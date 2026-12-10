-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Gamma.IntegerTail
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Exponential
@[expose] public section

namespace Stochastic.IntegerGamma
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

lemma gammaPDF_nat (n : Nat) (x : ℝ) (hx : 0 ≤ x) :
    gammaPDF ((n : ℝ)+1) 1 x = ENNReal.ofReal ((x^n*Real.exp (-x))/(Nat.factorial n : ℝ)) := by
  rw [gammaPDF,gammaPDFReal_nat n x hx]

lemma gamma_convolution_integrand (n : Nat) (x y : ℝ) :
    gammaPDF ((n : ℝ)+1) 1 y * gammaPDF 1 1 (-y+x) =
      (Icc (0 : ℝ) x).indicator
        (fun t => ENNReal.ofReal ((t^n*Real.exp (-x))/(Nat.factorial n : ℝ))) y := by
  by_cases hy : 0 ≤ y
  · by_cases hz : 0 ≤ -y+x
    · have hmem : y ∈ Icc (0 : ℝ) x := ⟨hy,by linarith⟩
      rw [Set.indicator_of_mem hmem,gammaPDF_nat n y hy]
      have hzero := gammaPDF_nat 0 (-y+x) hz
      simp only [Nat.cast_zero,zero_add,pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,div_one] at hzero
      rw [hzero,← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (pow_nonneg hy _) (Real.exp_pos _).le) (by positivity))]
      apply congrArg ENNReal.ofReal
      calc
        _ = y^n*(Real.exp (-y)*Real.exp (-(-y+x)))/(Nat.factorial n : ℝ) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 3; ring
    · have hnot : y ∉ Icc (0 : ℝ) x := by
        intro h
        exact hz (by linarith [h.2])
      rw [gammaPDF_of_neg (lt_of_not_ge hz),mul_zero,Set.indicator_of_notMem hnot]
  · have hnot : y ∉ Icc (0 : ℝ) x := fun h => hy h.1
    rw [gammaPDF_of_neg (lt_of_not_ge hy),zero_mul,Set.indicator_of_notMem hnot]

lemma gammaPDF_convolution (n : Nat) (x : ℝ) :
    lconvolution (gammaPDF ((n : ℝ)+1) 1) (gammaPDF 1 1) volume x =
      gammaPDF (((n+1 : Nat) : ℝ)+1) 1 x := by
  rw [lconvolution_def]
  simp_rw [gamma_convolution_integrand]
  rw [lintegral_indicator measurableSet_Icc]
  by_cases hx : 0 ≤ x
  · have continuous : Continuous
        (fun t : ℝ => (t^n*Real.exp (-x))/(Nat.factorial n : ℝ)) := by fun_prop
    have nonnegative : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 x),
        0 ≤ (t^n*Real.exp (-x))/(Nat.factorial n : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact div_nonneg (mul_nonneg (pow_nonneg ht.1 _) (Real.exp_pos _).le) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal continuous.integrableOn_Icc nonnegative,
      gammaPDF_nat (n+1) x hx]
    apply congrArg ENNReal.ofReal
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_div,intervalIntegral.integral_mul_const,
      integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero n),sub_zero]
    rw [Nat.factorial_succ]
    push_cast
    have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hx),Measure.restrict_empty,lintegral_zero_measure,
      gammaPDF_of_neg (lt_of_not_ge hx)]

/-- The sum of independent integer-shape Gamma and rate-one exponential
variables has the actual next-shape Gamma measure. -/
theorem gamma_convolution_exp (n : Nat) :
    (gammaMeasure ((n : ℝ)+1) 1).conv (expMeasure 1) =
      gammaMeasure (((n+1 : Nat) : ℝ)+1) 1 := by
  unfold expMeasure gammaMeasure
  rw [conv_withDensity_eq_lconvolution]
  · apply congrArg (Measure.withDensity volume)
    funext x
    exact gammaPDF_convolution n x
  · exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  · exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)

end Stochastic.IntegerGamma
