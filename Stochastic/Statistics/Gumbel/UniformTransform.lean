-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.MidpointCDF
public import Stochastic.Statistics.Gumbel.Lipschitz
@[expose] public section
namespace Stochastic.GumbelIdeal
open Set MeasureTheory ProbabilityTheory

noncomputable def transform (logit u : ℝ) : ℝ := logit-Real.log (-Real.log u)

theorem threshold_closed (logit u t : ℝ) (positive : 0<u) (less_one : u<1) :
    transform logit u≤t ↔ u≤Real.exp (-Real.exp (logit-t)) := by
  have clock_positive : 0< -Real.log u := by
    have h := Real.log_lt_log positive less_one
    rw [Real.log_one] at h
    linarith
  constructor
  · intro h
    have log_bound : logit-t≤Real.log (-Real.log u) := by unfold transform at h; linarith
    have bound := (Real.le_log_iff_exp_le clock_positive).mp log_bound
    exact (Real.log_le_iff_le_exp positive).mp (by linarith)
  · intro h
    have bound := (Real.log_le_iff_le_exp positive).mpr h
    have log_bound := (Real.le_log_iff_exp_le clock_positive).mpr (by linarith : Real.exp (logit-t)≤-Real.log u)
    unfold transform
    linarith

theorem threshold_open (logit u t : ℝ) (positive : 0<u) (less_one : u<1) :
    transform logit u<t ↔ u<Real.exp (-Real.exp (logit-t)) := by
  have clock_positive : 0< -Real.log u := by
    have h := Real.log_lt_log positive less_one
    rw [Real.log_one] at h
    linarith
  constructor
  · intro h
    have log_bound : logit-t<Real.log (-Real.log u) := by unfold transform at h; linarith
    have bound := (Real.lt_log_iff_exp_lt clock_positive).mp log_bound
    rw [← Real.exp_log positive]
    exact Real.exp_lt_exp.mpr (by linarith)
  · intro h
    have bound : Real.log u< -Real.exp (logit-t) :=
      Real.exp_lt_exp.mp (by simpa only [Real.exp_log positive] using h)
    have log_bound := (Real.lt_log_iff_exp_lt clock_positive).mpr (by linarith : Real.exp (logit-t)< -Real.log u)
    unfold transform
    linarith

theorem uniform_closed (t : ℝ) (inside : t∈Ioo (0 : ℝ) 1) :
    Probability.uniformUnit.measure.real (Iic t)=t := by
  have intersection : Iic t∩Ico (0 : ℝ) 1=Icc 0 t := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ico,mem_Icc]
    constructor
    · rintro ⟨upper,lower,_⟩
      exact ⟨lower,upper⟩
    · rintro ⟨lower,upper⟩
      exact ⟨upper,lower,upper.trans_lt inside.2⟩
  rw [Probability.uniformUnit,measureReal_restrict_apply measurableSet_Iic,intersection,
    Real.volume_real_Icc_of_le inside.1.le,sub_zero]

theorem uniform_open (t : ℝ) (inside : t∈Ioo (0 : ℝ) 1) :
    Probability.uniformUnit.measure.real (Iio t)=t := by
  have intersection : Iio t∩Ico (0 : ℝ) 1=Ico 0 t := by
    ext x
    simp only [mem_inter_iff,mem_Iio,mem_Ico]
    constructor
    · rintro ⟨upper,lower,_⟩
      exact ⟨lower,upper⟩
    · rintro ⟨lower,upper⟩
      exact ⟨upper,lower,upper.trans inside.2⟩
  rw [Probability.uniformUnit,measureReal_restrict_apply measurableSet_Iio,intersection,
    Real.volume_real_Ico_of_le inside.1.le,sub_zero]

theorem cdf_inside (logit t : ℝ) : Real.exp (-Real.exp (logit-t))∈Ioo (0 : ℝ) 1 := by
  refine ⟨Real.exp_pos _,?_⟩
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (Real.exp_pos _))

end Stochastic.GumbelIdeal
