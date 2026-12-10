-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric

@[expose] public section

namespace Stochastic.Numeric

/-- A total numerical result. Non-finite Float arithmetic returns the exact
rational shadow. Finite Float arithmetic carries its actual decoding. -/
inductive Total where
  | exact (reference : ℚ)
  | floating (certificate : Certificate)

def Total.reference : Total → ℚ
  | .exact reference => reference
  | .floating certificate => certificate.reference

def Total.represented : Total → ℚ
  | .exact reference => reference
  | .floating certificate => certificate.represented

def Total.radius : Total → ℚ
  | .exact _ => 0
  | .floating certificate => certificate.radius

/-- An exact, seed-specific deviation from a supplied rational target. This
certificate requires no probability law for the seed. -/
def Total.targetError (result : Total) (center : ℚ) : ℚ := |result.represented - center|

theorem Total.targetError_correct (result : Total) (center : ℚ) :
    |(result.represented : ℝ) - (center : ℝ)| = (result.targetError center : ℝ) := by
  simp only [Total.targetError, Rat.cast_abs, Rat.cast_sub]

def total (number : Input.Number) : Total :=
  match certify number with
  | none => .exact number.rational
  | some certificate => .floating certificate

/-- Reuse a checked IEEE decoding rather than normalizing a large rational
again when certifying a concrete execution. -/
theorem total_of_decoding (number : Input.Number) (represented : ℚ)
    (h : rationalValue number.floating = some represented) :
    total number = .floating ⟨number.floating, number.rational, represented, h⟩ := by
  have hc : certify number = some ⟨number.floating, number.rational, represented, h⟩ := by
    unfold certify
    split
    · rename_i hnone
      cases h.symm.trans hnone
    · rename_i actual hactual
      have he := Option.some.inj (hactual.symm.trans h)
      subst actual
      rfl
  unfold total
  rw [hc]

theorem total_of_nonfinite (number : Input.Number)
    (h : rationalValue number.floating = none) : total number = .exact number.rational := by
  have hc : certify number = none := by
    unfold certify
    split
    · rfl
    · rename_i actual hactual
      cases h.symm.trans hactual
  unfold total
  rw [hc]

theorem total_reference (number : Input.Number) : (total number).reference = number.rational := by
  unfold total
  split
  · rfl
  · rename_i certificate h
    exact certify_reference number certificate h

theorem Total.error_exact (result : Total) :
    |(result.represented : ℝ) - (result.reference : ℝ)| = (result.radius : ℝ) := by
  cases result with
  | exact reference => simp [Total.represented, Total.reference, Total.radius]
  | floating certificate => exact certificate.error_exact

theorem Total.radius_nonneg (result : Total) : 0 ≤ result.radius := by
  cases result with
  | exact _ => exact le_refl _
  | floating certificate => exact certificate.radius_nonneg

theorem Total.within (result : Total) (center threshold : ℚ)
    (h : |result.reference - center| < threshold) :
    |result.represented - center| < threshold + result.radius := by
  cases result with
  | exact reference => simpa only [Total.reference, Total.represented, Total.radius, add_zero] using h
  | floating certificate => exact certificate.within center threshold h

/-- This inclusion applies to every result, including overflow and NaN
fallbacks. The radius is observable and may depend on the seed. -/
theorem Total.bad_subset (result : Total) (center ε : ℝ)
    (h : ε + (result.radius : ℝ) ≤ |(result.represented : ℝ) - center|) :
    ε ≤ |(result.reference : ℝ) - center| := by
  have he := result.error_exact
  have ht := abs_sub_le (result.represented : ℝ) (result.reference : ℝ) center
  linarith

def Total.bad (center threshold : ℚ) (result : Total) : Prop :=
  (threshold : ℝ) + (result.radius : ℝ) ≤ |(result.represented : ℝ) - (center : ℝ)|

/-- Lift a rational reference guarantee through total numerical evaluation.
The law is a parameter, so this proof does not enumerate a concrete seed space. -/
theorem statistical_bound {α : Type*} (source : PMF α) (output : α → Total)
    (reference : α → ℚ) (center threshold : ℚ) (bound : ENNReal)
    (href : ∀ value, (output value).reference = reference value)
    (hstat : source.toOuterMeasure {value | threshold ≤ |reference value - center|} ≤ bound) :
    source.toOuterMeasure {value | Total.bad center threshold (output value)} ≤ bound := by
  apply (MeasureTheory.OuterMeasure.mono _ ?_).trans hstat
  intro value hvalue
  have h := (output value).bad_subset _ _ hvalue
  rw [href] at h
  exact_mod_cast h

end Stochastic.Numeric
