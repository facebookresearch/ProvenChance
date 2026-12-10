-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Input
public import Stochastic.Analysis.Mean

@[expose] public section

namespace Stochastic

open MeasureTheory
open scoped ENNReal

namespace Numeric

/-- Exact rational meaning of an IEEE significand and integral exponent. -/
def dyadic (sign : Float.Model.UnpackedFloat.Sign) (mantissa : Nat) (exponent : Int) : ℚ :=
  let magnitude : ℚ := match exponent with
    | .ofNat n => (mantissa : ℚ) * 2 ^ n
    | .negSucc n => (mantissa : ℚ) / 2 ^ (n + 1)
  match sign with
  | .positive => magnitude
  | .negative => -magnitude

/-- Decode using Lean 4.36's IEEE model. Infinity and NaN have no rational value;
both signed zeros represent zero. No decimal rendering participates in the proof. -/
def rationalValue (value : Float) : Option ℚ :=
  match value.toModel.unpack with
  | .zero _ => some 0
  | .finite sign mantissa exponent _ => some (dyadic sign mantissa exponent)
  | .infinity _ | .notANumber => none

/-- A result carries the exact reference and a checked decoding of its Float. -/
structure Certificate where
  value : Float
  reference : ℚ
  represented : ℚ
  decoding : rationalValue value = some represented

instance : MeasurableSpace Certificate := ⊤
instance : DiscreteMeasurableSpace Certificate := ⟨fun _ => trivial⟩

def Certificate.radius (c : Certificate) : ℚ := |c.represented - c.reference|

theorem Certificate.radius_nonneg (c : Certificate) : 0 ≤ c.radius := abs_nonneg _

theorem Certificate.error_exact (c : Certificate) :
    |(c.represented : ℝ) - (c.reference : ℝ)| = (c.radius : ℝ) := by
  simp [Certificate.radius]

theorem Certificate.within (c : Certificate) (center ε : ℚ)
    (h : |c.reference - center| < ε) : |c.represented - center| < ε + c.radius := by
  have he := abs_sub_le c.represented c.reference center
  dsimp [Certificate.radius]
  linarith

/-- Certifying the actual result measures all input-conversion and arithmetic
error together. Failed or non-finite executions do not receive a certificate. -/
def certify (number : Input.Number) : Option Certificate :=
  match h : rationalValue number.floating with
  | none => none
  | some represented => some ⟨number.floating, number.rational, represented, h⟩

theorem certify_reference (number : Input.Number) (c : Certificate)
    (h : certify number = some c) : c.reference = number.rational := by
  unfold certify at h
  split at h
  · contradiction
  · cases h
    rfl

theorem certify_value (number : Input.Number) (c : Certificate)
    (h : certify number = some c) : c.value = number.floating := by
  unfold certify at h
  split at h
  · contradiction
  · cases h
    rfl

noncomputable def bad (center ε : ℝ) : Option Certificate → Prop
  | none => False
  | some c => ε + (c.radius : ℝ) ≤ |(c.represented : ℝ) - center|

theorem bad_subset (center ε : ℝ) (number : Input.Number)
    (h : bad center ε (certify number)) : ε ≤ |(number.rational : ℝ) - center| := by
  cases hc : certify number with
  | none => simp only [hc, bad] at h
  | some c =>
    have href := certify_reference number c hc
    rw [hc] at h
    change ε + (c.radius : ℝ) ≤ |(c.represented : ℝ) - center| at h
    have he := c.error_exact
    rw [href] at he
    linarith [abs_sub_le (c.represented : ℝ) (number.rational : ℝ) center]

end Numeric

namespace MeanOps

/-- The floating computation and its exact reference share every sampling
choice and every arithmetic operation's chronological position. -/
def audited : MeanOps Input.Number where
  zero := ⟨0, 0.0⟩
  add a b := ⟨a.rational + b.rational, a.floating + b.floating⟩
  divideByNat a n := ⟨a.rational / (n : ℚ), a.floating / n.toFloat⟩

theorem audited_rational_hom : Hom audited rational Input.Number.rational :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem audited_floating_hom : Hom audited floating Input.Number.floating :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end MeanOps

def certifiedMean (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) : Program (Option Numeric.Certificate) :=
  (sampleMean MeanOps.audited n hn m hm data).map Numeric.certify

/-- The Float confidence interval includes its computed error radius. This
theorem needs no unproved uniform rounding bound, and includes decimal conversion.
The probability is that of the ideal sampling law; RNG transfer is separate. -/
theorem certifiedMean_bound (n : Nat) (hn : 0 < n) (m : Nat) (hm : 0 < m)
    (data : Fin m → Input.Number) (ε : ℚ) (hε : 0 < ε) :
    (certifiedMean n hn m hm data).law.toOuterMeasure
        {c | Numeric.bad (populationMean (fun i => (data i).rational)) ε c} ≤
      ENNReal.ofReal (rationalDeviationBound (fun i => (data i).rational) n ε : ℝ) := by
  have h := rationalDeviationBound_correct n hn m hm (fun i => (data i).rational) ε hε
  have hr : (sampleMean MeanOps.audited n hn m hm data).map Input.Number.rational =
      sampleMean MeanOps.rational n hn m hm (fun i => (data i).rational) := by
    simpa only [Function.comp_def] using
      sampleMean_map MeanOps.audited MeanOps.rational Input.Number.rational
        MeanOps.audited_rational_hom n hn m hm data
  rw [← hr, Program.law_map, PMF.toOuterMeasure_map_apply] at h
  rw [certifiedMean, Program.law_map, PMF.toOuterMeasure_map_apply]
  apply le_trans (OuterMeasure.mono _ ?_) h
  intro number hnumber
  exact Numeric.bad_subset _ _ number hnumber

end Stochastic
