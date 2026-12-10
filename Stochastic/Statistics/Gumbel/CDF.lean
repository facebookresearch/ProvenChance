-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.Exponential.RaceWinner
@[expose] public section
namespace Stochastic.GumbelIdeal
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def score (logit : ℝ) : Measure ℝ :=
  (expMeasure (Real.exp logit)).map (fun x => -Real.log x)

instance probability (logit : ℝ) : IsProbabilityMeasure (score logit) := by
  let := isProbabilityMeasure_expMeasure (Real.exp_pos logit)
  unfold score
  infer_instance

theorem positive_clock (rate : ℝ) (positive : 0<rate) : ∀ᵐ x ∂expMeasure rate,0<x := by
  let := isProbabilityMeasure_expMeasure positive
  have mass : (expMeasure rate).real (Ioi 0)=1 := by
    rw [ExponentialRace.survival rate positive]
    norm_num
  have empty : (expMeasure rate) (Ioi 0)ᶜ=0 := by
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    rw [measureReal_compl measurableSet_Ioi,probReal_univ,mass,sub_self]
  exact ae_iff.mpr empty

theorem closed_cdf (logit threshold : ℝ) :
    (score logit).real (Iic threshold)=Real.exp (-Real.exp (logit-threshold)) := by
  let := isProbabilityMeasure_expMeasure (Real.exp_pos logit)
  rw [score,map_measureReal_apply (by fun_prop) measurableSet_Iic]
  calc
    _=(expMeasure (Real.exp logit)).real (Ici (Real.exp (-threshold))) := by
      apply measureReal_congr
      filter_upwards [positive_clock (Real.exp logit) (Real.exp_pos logit)] with x positive
      change -Real.log x≤threshold ↔ Real.exp (-threshold)≤x
      have negation : (-Real.log x≤threshold) ↔ (-threshold≤Real.log x) := by
        constructor <;> intro h <;> linarith
      rw [negation,Real.le_log_iff_exp_le positive]
    _=Real.exp (-Real.exp (logit-threshold)) := by
      rw [ExponentialRace.survival_closed _ (Real.exp_pos logit),ite_eq_left (Real.exp_pos _).le]
      congr 1
      rw [sub_eq_add_neg,Real.exp_add]

theorem open_cdf (logit threshold : ℝ) :
    (score logit).real (Iio threshold)=Real.exp (-Real.exp (logit-threshold)) := by
  let := isProbabilityMeasure_expMeasure (Real.exp_pos logit)
  rw [score,map_measureReal_apply (by fun_prop) measurableSet_Iio]
  calc
    _=(expMeasure (Real.exp logit)).real (Ioi (Real.exp (-threshold))) := by
      apply measureReal_congr
      filter_upwards [positive_clock (Real.exp logit) (Real.exp_pos logit)] with x positive
      change -Real.log x<threshold ↔ Real.exp (-threshold)<x
      have negation : (-Real.log x<threshold) ↔ (-threshold<Real.log x) := by
        constructor <;> intro h <;> linarith
      rw [negation,Real.lt_log_iff_exp_lt positive]
    _=Real.exp (-Real.exp (logit-threshold)) := by
      rw [ExponentialRace.survival _ (Real.exp_pos logit),ite_eq_left (Real.exp_pos _).le]
      congr 1
      rw [sub_eq_add_neg,Real.exp_add]

end Stochastic.GumbelIdeal
