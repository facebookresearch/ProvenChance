-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.PowerTailPValueOrder
@[expose] public section

namespace Stochastic.PowerTailMin
open MeasureTheory Numeric

def rational (N m₁ m₂ : Nat) (C₁ C₂ : ℚ) (score : ℚ) : ℚ :=
  min (PowerTailPValue.rational N m₁ C₁ score) (PowerTailPValue.rational N m₂ C₂ score)

theorem rational_nonnegative (N m₁ m₂ : Nat) (C₁ C₂ : ℚ) (h₁ : 0<C₁) (h₂ : 0<C₂) (score : ℚ) :
    0 ≤ rational N m₁ m₂ C₁ C₂ score :=
  le_min (PowerTailPValue.rational_nonnegative N m₁ C₁ h₁ score)
    (PowerTailPValue.rational_nonnegative N m₂ C₂ h₂ score)

theorem rational_le_one (N m₁ m₂ : Nat) (C₁ C₂ : ℚ) (score : ℚ) :
    rational N m₁ m₂ C₁ C₂ score ≤ 1 :=
  (min_le_left _ _).trans (PowerTailPValue.rational_le_one N m₁ C₁ score)

def input (N m₁ m₂ : Nat) (C₁ C₂ : ℚ) (h₁ : 0<C₁) (h₂ : 0<C₂) (score : ℚ) : UnitFloatUp.Input :=
  ⟨rational N m₁ m₂ C₁ C₂ score,rational_nonnegative N m₁ m₂ C₁ C₂ h₁ h₂ score,
    rational_le_one N m₁ m₂ C₁ C₂ score⟩

def native (N m₁ m₂ : Nat) (C₁ C₂ : ℚ) (h₁ : 0<C₁) (h₂ : 0<C₂) (score : ℚ) : Float :=
  UnitFloatUp.native (input N m₁ m₂ C₁ C₂ h₁ h₂ score)

theorem native_finite (N m₁ m₂ : Nat) (C₁ C₂ : ℚ) (h₁ : 0<C₁) (h₂ : 0<C₂) (score : ℚ) :
    (native N m₁ m₂ C₁ C₂ h₁ h₂ score).isFinite=true := UnitFloatUp.finite _

theorem native_conservative (N m₁ m₂ : Nat) (C₁ C₂ : ℚ) (h₁ : 0<C₁) (h₂ : 0<C₂) (score : ℚ) :
    (rational N m₁ m₂ C₁ C₂ score:ℝ) ≤ IEEE.real (native N m₁ m₂ C₁ C₂ h₁ h₂ score) := by
  simpa only [input,native] using! UnitFloatUp.real_conservative (input N m₁ m₂ C₁ C₂ h₁ h₂ score)

/-- Combining two proved antitone envelopes of the same statistic retains
calibration. This theorem is not a minimum-of-arbitrary-p-values rule. -/
theorem raw_calibrated {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (program : Program Ω) (N m₁ m₂ : Nat) (C₁ C₂ : ℚ) (h₁ : 0<C₁) (h₂ : 0<C₂)
    (score : Ω → ℚ) (hscore : Measurable score) (centered : Ω → ℝ)
    (center : ∀ value, (score value:ℝ)-(N:ℝ) ≤ centered value)
    (moment₁ : program.expect (fun value => centered value^(2*m₁)) ≤ (C₁:ℝ))
    (moment₂ : program.expect (fun value => centered value^(2*m₂)) ≤ (C₂:ℝ))
    (alpha : ℝ) (h0 : 0≤alpha) (h1 : alpha≤1) :
    program.law.toOuterMeasure {value | (rational N m₁ m₂ C₁ C₂ (score value):ℝ) ≤ alpha} ≤
      ENNReal.ofReal alpha := by
  have h := ScalarPValue.min_calibrated program.law.toOuterMeasure score
    (fun s => (PowerTailPValue.rational N m₁ C₁ s:ℝ))
    (fun s => (PowerTailPValue.rational N m₂ C₂ s:ℝ))
    (PowerTailPValue.cast_rational_antitone N m₁ C₁ h₁)
    (PowerTailPValue.cast_rational_antitone N m₂ C₂ h₂) alpha (ENNReal.ofReal alpha)
    (PowerTailPValue.raw_calibrated program N m₁ C₁ h₁ score hscore centered center moment₁ alpha h0 h1)
    (PowerTailPValue.raw_calibrated program N m₂ C₂ h₂ score hscore centered center moment₂ alpha h0 h1)
  simpa only [rational,Rat.cast_min] using! h

theorem native_calibrated {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (program : Program Ω) (N m₁ m₂ : Nat) (C₁ C₂ : ℚ) (h₁ : 0<C₁) (h₂ : 0<C₂)
    (score : Ω → ℚ) (hscore : Measurable score) (centered : Ω → ℝ)
    (center : ∀ value, (score value:ℝ)-(N:ℝ) ≤ centered value)
    (moment₁ : program.expect (fun value => centered value^(2*m₁)) ≤ (C₁:ℝ))
    (moment₂ : program.expect (fun value => centered value^(2*m₂)) ≤ (C₂:ℝ))
    (alpha : ℝ) (h0 : 0≤alpha) (h1 : alpha≤1) :
    program.law.toOuterMeasure {value | IEEE.real (native N m₁ m₂ C₁ C₂ h₁ h₂ (score value)) ≤ alpha} ≤
      ENNReal.ofReal alpha := by
  apply (program.law.toOuterMeasure.mono (show
    {value | IEEE.real (native N m₁ m₂ C₁ C₂ h₁ h₂ (score value)) ≤ alpha} ⊆
    {value | (rational N m₁ m₂ C₁ C₂ (score value):ℝ) ≤ alpha} from ?_)).trans
    (raw_calibrated program N m₁ m₂ C₁ C₂ h₁ h₂ score hscore centered center moment₁ moment₂ alpha h0 h1)
  intro value accepted
  exact (native_conservative N m₁ m₂ C₁ C₂ h₁ h₂ (score value)).trans accepted

end Stochastic.PowerTailMin
