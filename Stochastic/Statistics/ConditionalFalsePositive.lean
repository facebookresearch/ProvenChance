-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Expectation
public import Mathlib.MeasureTheory.Order.Group.Lattice
@[expose] public section
namespace Stochastic.ConditionalFalsePositive
open MeasureTheory
open scoped BigOperators

noncomputable def rate {Key : Type*} (D : Nat) (events : Fin D → Set Key) (key : Key) : ℝ :=
  (∑ d : Fin D,(events d).indicator (fun _ => (1 : ℝ)) key)/(D : ℝ)

theorem rate_nonnegative {Key : Type*} (D : Nat) (events : Fin D → Set Key) (key : Key) :
    0≤rate D events key := by
  unfold rate
  exact div_nonneg (Finset.sum_nonneg (fun d _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    (Nat.cast_nonneg _)

/-- The document distribution is uniform over a fixed finite family, while
all documents reuse the same key. Only the key is averaged in this mean. -/
theorem mean_rate {Key : Type*} [MeasurableSpace Key] [MeasurableSingletonClass Key]
    (p : Program Key) (D : Nat) (events : Fin D → Set Key)
    (measurable : ∀ d,MeasurableSet (events d)) :
    p.expect (rate D events)=(∑ d : Fin D,p.law.toMeasure.real (events d))/(D : ℝ) := by
  unfold rate
  have div_eq : (fun key => (∑ d : Fin D,(events d).indicator (fun _ => (1 : ℝ)) key)/(D : ℝ))=
      (fun key => (D : ℝ)⁻¹*(∑ d : Fin D,(events d).indicator (fun _ => (1 : ℝ)) key)) := by
    funext key
    ring
  rw [div_eq,Program.expect_mul,Program.expect_sum]
  simp_rw [Program.expect_eq_integral,integral_indicator_const (1 : ℝ) (measurable _),smul_eq_mul,mul_one]
  ring

/-- A calibrated detector need not be calibrated for every realized key.
This theorem bounds the key-law mass of keys whose conditional document
false-positive rate exceeds a chosen threshold. -/
theorem bad_key_probability {Key : Type*} [MeasurableSpace Key] [MeasurableSingletonClass Key]
    (p : Program Key) (D : Nat) (events : Fin D → Set Key)
    (measurable : ∀ d,MeasurableSet (events d)) (threshold : ℝ) (positive : 0<threshold) :
    p.law.toMeasure.real {key | threshold≤rate D events key}≤
      ((∑ d : Fin D,p.law.toMeasure.real (events d))/(D : ℝ))/threshold := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (rate_nonnegative D events))
    (Program.integrable_law p (rate D events)) threshold
  rw [← Program.expect_eq_integral,mean_rate p D events measurable] at h
  exact (le_div_iff₀ positive).mpr (by simpa only [mul_comm] using h)

end Stochastic.ConditionalFalsePositive
