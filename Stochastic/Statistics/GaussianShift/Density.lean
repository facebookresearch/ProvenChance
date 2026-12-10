-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Analysis.NeymanPearson
@[expose] public section

namespace Stochastic.GaussianShift
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable def density (shift x : ℝ) : ℝ := Real.exp (shift*x-shift^2/2)

@[fun_prop] theorem measurable_density (shift : ℝ) : Measurable (density shift) := by
  unfold density
  fun_prop

theorem density_positive (shift x : ℝ) : 0<density shift x := Real.exp_pos _

theorem pdfReal_factor (shift x : ℝ) :
    gaussianPDFReal shift (1 : ℝ≥0) x=gaussianPDFReal 0 1 x*density shift x := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,density]
  have h : -(x-shift)^2/2 = -x^2/2+(shift*x-shift^2/2) := by ring
  rw [h,Real.exp_add]
  ring

theorem pdf_factor (shift x : ℝ) :
    gaussianPDF shift (1 : ℝ≥0) x=gaussianPDF 0 1 x*ENNReal.ofReal (density shift x) := by
  rw [gaussianPDF,pdfReal_factor,ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  rfl

/-- Translation of the standard Gaussian has its derived positive likelihood
ratio. No abstract source-density assumption is supplied by the caller. -/
theorem measure_eq_withDensity (shift : ℝ) :
    gaussianReal shift (1 : ℝ≥0)=(gaussianReal 0 1).withDensity
      (fun x => ENNReal.ofReal (density shift x)) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num),gaussianReal_of_var_ne_zero _ (by norm_num),
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  funext x
  exact pdf_factor shift x

end Stochastic.GaussianShift
