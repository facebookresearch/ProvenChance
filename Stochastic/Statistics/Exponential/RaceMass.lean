-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.Exponential.RaceIntegral
@[expose] public section
namespace Stochastic.ExponentialRace
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

theorem measure_density (rate : ℝ) : expMeasure rate=volume.withDensity (exponentialPDF rate) := rfl

theorem density_real (rate : ℝ) (positive : 0<rate) (x : ℝ) :
    (exponentialPDF rate x).toReal=if 0≤x then rate*Real.exp (-(rate*x)) else 0 := by
  rw [exponentialPDF_eq,ENNReal.toReal_ofReal]
  split_ifs <;> positivity

theorem density_finite (rate x : ℝ) : exponentialPDF rate x<∞ := by
  rw [exponentialPDF]
  exact ENNReal.ofReal_lt_top

theorem sum_positive {n : Nat} (rates : Fin (n+1) → ℝ) (positive : ∀ i,0<rates i) :
    0<∑ i,rates i :=
  Finset.sum_pos (fun i _ => positive i) ⟨0,Finset.mem_univ _⟩

theorem weighted_survival {n : Nat} (rates : Fin (n+1) → ℝ) (positive : ∀ i,0<rates i)
    (index : Fin (n+1)) (x : ℝ) :
    (exponentialPDF (rates index) x).toReal *
      (∏ j : Fin n,if 0≤x then Real.exp (-(rates (index.succAbove j)*x)) else 1)=
        if 0≤x then rates index*Real.exp (-((∑ i,rates i)*x)) else 0 := by
  rw [density_real _ (positive index)]
  split_ifs with nonnegative
  · rw [← Real.exp_sum,mul_assoc,← Real.exp_add]
    have sum : -(rates index*x)+(∑ j : Fin n,-(rates (index.succAbove j)*x))=
        -((∑ i,rates i)*x) := by
      rw [index.sum_univ_succAbove,Finset.sum_neg_distrib,← Finset.sum_mul]
      ring
    rw [sum]
  · simp only [zero_mul]

/-- Each clock wins with probability exactly its rate divided by the sum
of all rates. This is the analytic content of the ideal Gumbel-max law. -/
theorem win_mass {n : Nat} (rates : Fin (n+1) → ℝ) (positive : ∀ i,0<rates i)
    (index : Fin (n+1)) :
    (Measure.pi (fun i => expMeasure (rates i))).real (strictWin index)=rates index/(∑ i,rates i) := by
  rw [win_integral rates positive index,measure_density,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (exponentialPDF (rates index)) by unfold exponentialPDF; fun_prop)
      (Filter.Eventually.of_forall (density_finite (rates index)))]
  simp only [smul_eq_mul,weighted_survival rates positive index]
  have set_form :
      (fun x => if 0≤x then rates index*Real.exp (-((∑ i,rates i)*x)) else 0)=
        (Ici 0).indicator (fun x => rates index*Real.exp ((-(∑ i,rates i))*x)) := by
    funext x
    simp only [Set.indicator_apply,mem_Ici,neg_mul]
  rw [set_form,integral_indicator measurableSet_Ici,integral_const_mul,
    integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_lt_zero.mpr (sum_positive rates positive))]
  simp only [mul_zero,Real.exp_zero]
  ring

end Stochastic.ExponentialRace
