-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric
public import Stochastic.Optional

@[expose] public section

namespace Stochastic.Numeric.Budget

/-- A budget is selected before the operation. It is not the measured final
discrepancy of a rational shadow execution. -/
structure Plan where
  allowance : ℚ
  nonneg : 0 ≤ allowance

/-- The state carries an IEEE decoding and a propagated budget, not an exact
reference trajectory. Decoded operands have binary64's bounded bit lengths;
the propagated rational radius can grow through nonlinear updates. -/
structure Value where
  floating : Float
  represented : ℚ
  decoding : Numeric.rationalValue floating = some represented
  radius : ℚ
  nonneg : 0 ≤ radius

instance : MeasurableSpace Value := ⊤
instance : DiscreteMeasurableSpace Value := ⟨fun _ => trivial⟩

noncomputable def Value.Related (value : Value) (exact : ℝ) : Prop :=
  |(value.represented : ℝ)-exact| ≤ (value.radius : ℝ)

def Value.ofCertificate (c : Numeric.Certificate) : Value :=
  ⟨c.value, c.represented, c.decoding, c.radius, c.radius_nonneg⟩

theorem Value.ofCertificate_related (c : Numeric.Certificate) :
    (Value.ofCertificate c).Related (c.reference : ℝ) := by
  change |(c.represented : ℝ)-(c.reference : ℝ)| ≤ (c.radius : ℝ)
  exact c.error_exact.le

/-- A local check uses only decoded operands and the actual IEEE result. Its
cost does not grow with the denominator of an exact full-program trajectory.
Nonfinite results and budget violations both return explicit failure. -/
def finish (plan : Plan) (floating : Float) (target radius : ℚ) (hr : 0 ≤ radius) : Option Value :=
  match h : Numeric.rationalValue floating with
  | none => none
  | some represented =>
    if |represented-target| ≤ plan.allowance then
      some ⟨floating, represented, h, radius, hr⟩
    else none

theorem finish_sound (plan : Plan) (floating : Float) (target radius : ℚ) (hr : 0 ≤ radius)
    (result : Value) (h : finish plan floating target radius hr = some result) :
    |result.represented-target| ≤ plan.allowance ∧ result.radius = radius ∧ result.floating = floating := by
  unfold finish at h
  split at h
  · contradiction
  · split at h
    · cases h
      exact ⟨‹_›, rfl, rfl⟩
    · contradiction

def add (plan : Plan) (a b : Value) : Option Value :=
  finish plan (a.floating+b.floating) (a.represented+b.represented)
    (a.radius+b.radius+plan.allowance) (by linarith [a.nonneg, b.nonneg, plan.nonneg])

theorem add_related (plan : Plan) (a b result : Value) (x y : ℝ)
    (ha : a.Related x) (hb : b.Related y) (h : add plan a b = some result) :
    result.Related (x+y) := by
  obtain ⟨hl, hr, _⟩ := finish_sound plan _ _ _ _ result h
  have hlR : |(result.represented : ℝ)-((a.represented : ℝ)+b.represented)| ≤
      (plan.allowance : ℝ) := by exact_mod_cast hl
  have ht : |((a.represented : ℝ)+b.represented)-(x+y)| ≤
      |(a.represented : ℝ)-x|+|(b.represented : ℝ)-y| := by
    rw [show ((a.represented : ℝ)+b.represented)-(x+y) =
      ((a.represented : ℝ)-x)+((b.represented : ℝ)-y) by ring]
    exact abs_add_le _ _
  unfold Value.Related at ha hb ⊢
  rw [hr]
  push_cast
  linarith [abs_sub_le (result.represented : ℝ) ((a.represented : ℝ)+b.represented) (x+y)]

def sub (plan : Plan) (a b : Value) : Option Value :=
  finish plan (a.floating-b.floating) (a.represented-b.represented)
    (a.radius+b.radius+plan.allowance) (by linarith [a.nonneg, b.nonneg, plan.nonneg])

theorem sub_related (plan : Plan) (a b result : Value) (x y : ℝ)
    (ha : a.Related x) (hb : b.Related y) (h : sub plan a b = some result) :
    result.Related (x-y) := by
  obtain ⟨hl, hr, _⟩ := finish_sound plan _ _ _ _ result h
  have hlR : |(result.represented : ℝ)-((a.represented : ℝ)-b.represented)| ≤
      (plan.allowance : ℝ) := by exact_mod_cast hl
  have ht : |((a.represented : ℝ)-b.represented)-(x-y)| ≤
      |(a.represented : ℝ)-x|+|(b.represented : ℝ)-y| := by
    rw [show ((a.represented : ℝ)-b.represented)-(x-y) =
      ((a.represented : ℝ)-x)-((b.represented : ℝ)-y) by ring]
    exact abs_sub _ _
  unfold Value.Related at ha hb ⊢
  rw [hr]
  push_cast
  linarith [abs_sub_le (result.represented : ℝ) ((a.represented : ℝ)-b.represented) (x-y)]

theorem multiplication_error (a b x y r s : ℝ) (hr : 0 ≤ r)
    (ha : |a-x| ≤ r) (hb : |b-y| ≤ s) :
    |a*b-x*y| ≤ |a| *s+|b| *r+r*s := by
  have hid : a*b-x*y = a*(b-y)+(a-x)*y := by ring
  have hy : |y| ≤ |b|+s := by
    have hdiff := abs_sub_abs_le_abs_sub y b
    rw [abs_sub_comm y b] at hdiff
    linarith
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left hb (abs_nonneg a)
  have h2 := mul_le_mul ha hy (abs_nonneg y) hr
  nlinarith

def mul (plan : Plan) (a b : Value) : Option Value :=
  finish plan (a.floating*b.floating) (a.represented*b.represented)
    (plan.allowance+|a.represented| *b.radius+|b.represented| *a.radius+a.radius*b.radius)
    (by
      have ha := a.nonneg
      have hb := b.nonneg
      have hp := plan.nonneg
      positivity)

theorem mul_related (plan : Plan) (a b result : Value) (x y : ℝ)
    (ha : a.Related x) (hb : b.Related y) (h : mul plan a b = some result) :
    result.Related (x*y) := by
  obtain ⟨hl, hr, _⟩ := finish_sound plan _ _ _ _ result h
  have hlR : |(result.represented : ℝ)-(a.represented : ℝ)*b.represented| ≤
      (plan.allowance : ℝ) := by exact_mod_cast hl
  have he := multiplication_error (a.represented : ℝ) b.represented x y
    a.radius b.radius (Rat.cast_nonneg.mpr a.nonneg) ha hb
  unfold Value.Related
  rw [hr]
  push_cast
  linarith [abs_sub_le (result.represented : ℝ) ((a.represented : ℝ)*b.represented) (x*y)]

/-- Divide by the divisor's decoded rational value, including power-of-two
scaling. Only nonzero decoding is required; the divisor's radius is not used. -/
def divideExact (plan : Plan) (a divisor : Value) (_hd : divisor.represented ≠ 0) : Option Value :=
  finish plan (a.floating/divisor.floating) (a.represented/divisor.represented)
    (a.radius/|divisor.represented|+plan.allowance)
    (add_nonneg (div_nonneg a.nonneg (abs_nonneg _)) plan.nonneg)

theorem divideExact_related (plan : Plan) (a divisor result : Value) (x : ℝ)
    (hd : divisor.represented ≠ 0) (ha : a.Related x)
    (h : divideExact plan a divisor hd = some result) :
    result.Related (x/(divisor.represented : ℝ)) := by
  obtain ⟨hl, hr, _⟩ := finish_sound plan _ _ _ _ result h
  have hlR : |(result.represented : ℝ)-(a.represented : ℝ)/divisor.represented| ≤
      (plan.allowance : ℝ) := by exact_mod_cast hl
  have he : |(a.represented : ℝ)/divisor.represented-x/divisor.represented| ≤
      (a.radius : ℝ)/|(divisor.represented : ℝ)| := by
    rw [← sub_div, abs_div]
    exact div_le_div_of_nonneg_right ha (abs_nonneg _)
  unfold Value.Related
  rw [hr]
  push_cast
  linarith [abs_sub_le (result.represented : ℝ)
    ((a.represented : ℝ)/divisor.represented) (x/divisor.represented)]

end Stochastic.Numeric.Budget
