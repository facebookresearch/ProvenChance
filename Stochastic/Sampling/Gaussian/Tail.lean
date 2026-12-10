-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.GaussianBounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
@[expose] public section
namespace Stochastic.GaussianCDF
open MeasureTheory Set Filter
open scoped Topology

theorem density_derivative (x : ℝ) : HasDerivAt density (-x*density x) x := by
  unfold density
  convert ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp.const_mul
    (Real.sqrt (2*Real.pi))⁻¹) using 1 <;> simp only [Pi.pow_apply, Pi.neg_apply, id_eq]; ring

theorem density_tendsto_zero : Tendsto density atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : Nat) ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ)<2)
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).const_mul
    (Real.sqrt (2*Real.pi))⁻¹
  unfold density
  simpa only [Function.comp_apply, mul_zero, neg_div] using h

theorem integrable_mul_density : Integrable (fun x : ℝ => x*density x) volume := by
  have h := (_root_.integrable_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)).const_mul
    (Real.sqrt (2*Real.pi))⁻¹
  convert h using 1
  funext x
  unfold density
  rw [show -(1/2 : ℝ)*x^2 = -x^2/2 by ring]
  ring

theorem integral_mul_density_tail (a : ℝ) :
    (∫ x in Ioi a, x*density x) = density a := by
  have hi : IntegrableOn (fun x : ℝ => -x*density x) (Ioi a) volume := by
    convert (integrable_mul_density.const_mul (-1)).integrableOn (s := Ioi a) using 1
    funext x
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x (_ : x ∈ Ici a) => density_derivative x)
    hi density_tendsto_zero
  simp only [neg_mul, integral_neg, zero_sub] at h
  linarith

theorem cdf_tail_integral (a : ℝ) :
    1-cdf a = ∫ x in Ioi a, density x := by
  have h := integral_add_compl (s := Ioi a) measurableSet_Ioi density_integrable
  rw [compl_Ioi, ← cdf_density, density_integral] at h
  linarith

/-- Mills' upper bound applies to the actual standard normal CDF. -/
theorem mills_upper (a : ℝ) (ha : 0<a) : 1-cdf a ≤ density a/a := by
  have hm : (∫ x in Ioi a, a*density x) ≤ ∫ x in Ioi a, x*density x := by
    apply setIntegral_mono_on ((density_integrable.const_mul a).integrableOn (s := Ioi a))
      (integrable_mul_density.integrableOn (s := Ioi a)) measurableSet_Ioi
    intro x hx
    exact mul_le_mul_of_nonneg_right hx.le (density_positive x).le
  rw [integral_const_mul, integral_mul_density_tail, ← cdf_tail_integral] at hm
  exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hm)

end Stochastic.GaussianCDF
