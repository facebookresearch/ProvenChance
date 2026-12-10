-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.LimitedMedianBound
@[expose] public section
namespace Stochastic.LimitedMedian
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem bound_eq (rows m : Nat) (hrows : 0 < rows) :
    bound rows m=2*(24*(m : ℝ)/(rows : ℝ))^m := by
  have hr : (rows : ℝ) ≠ 0 := by exact_mod_cast hrows.ne'
  have hx : ((rows : ℝ)/4)^m ≠ 0 := pow_ne_zero _ (div_ne_zero hr (by norm_num))
  unfold bound
  calc
    _ = 2*(6*(m : ℝ))^m/((rows : ℝ)/4)^m := by
      rw [show 2*m=m+m by omega,pow_add]
      field_simp
    _ = 2*((6*(m : ℝ))/((rows : ℝ)/4))^m := by
      conv_rhs => rw [div_pow]
      exact mul_div_assoc _ _ _
    _ = _ := by
      have he : (6*(m : ℝ))/((rows : ℝ)/4)=24*(m : ℝ)/(rows : ℝ) := by
        field_simp
        ring
      rw [he]

theorem median_rate {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (half m : Nat) (hm : 0 < m) (p : Program α)
    (X : Fin (2*half+1) → Ω → α) (hX : ∀ i, Measurable (X i))
    (hindependent : LimitedIndependent (2*m) X μ)
    (hlaw : ∀ i, μ.map (X i)=p.law.toMeasure)
    (estimate : Fin (2*half+1) → α → ℝ) (mean epsilon : ℝ)
    (hfail : ∀ i, p.law.toMeasure {value | epsilon ≤ |estimate i value-mean|} ≤
      ENNReal.ofReal (1/4 : ℝ)) :
    μ {omega | epsilon ≤ |Statistics.median half (fun i => estimate i (X i omega))-mean|} ≤
      ENNReal.ofReal (2*(24*(m : ℝ)/((2*half+1 : Nat) : ℝ))^m) := by
  simpa only [bound_eq (2*half+1) m (by omega)] using
    median_bound half m hm p X hX hindependent hlaw estimate mean epsilon hfail

end Stochastic.LimitedMedian
