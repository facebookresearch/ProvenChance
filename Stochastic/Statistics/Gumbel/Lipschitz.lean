-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.Gumbel.CDF
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section
namespace Stochastic.GumbelIdeal

theorem cdf_derivative (logit t : ℝ) :
    HasDerivAt (fun x => Real.exp (-Real.exp (logit-x)))
      (Real.exp (logit-t)*Real.exp (-Real.exp (logit-t))) t := by
  convert (((hasDerivAt_id t).const_sub logit).exp.neg.exp) using 1 <;> simp only [id_eq,Pi.neg_apply]; ring

theorem density_bound (logit t : ℝ) :
    |Real.exp (logit-t)*Real.exp (-Real.exp (logit-t))|≤1 := by
  rw [abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
  have bound : Real.exp (logit-t)≤Real.exp (Real.exp (logit-t)) := by
    linarith [Real.add_one_le_exp (Real.exp (logit-t))]
  have multiplied := mul_le_mul_of_nonneg_right bound (Real.exp_pos (-Real.exp (logit-t))).le
  have unit : Real.exp (Real.exp (logit-t))*Real.exp (-Real.exp (logit-t))=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [unit] at multiplied
  exact multiplied

theorem cdf_lipschitz (logit : ℝ) : LipschitzWith 1 (fun x => Real.exp (-Real.exp (logit-x))) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun t => (cdf_derivative logit t).differentiableAt)
  intro t
  rw [(cdf_derivative logit t).deriv]
  apply NNReal.coe_le_coe.mp
  simpa only [coe_nnNorm,NNReal.coe_one,Real.norm_eq_abs] using density_bound logit t

theorem cdf_difference (logit a b : ℝ) :
    |Real.exp (-Real.exp (logit-a))-Real.exp (-Real.exp (logit-b))|≤|a-b| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (cdf_lipschitz logit).dist_le_mul a b

end Stochastic.GumbelIdeal
