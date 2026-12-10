-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.PowerTailPValue
public import Stochastic.Statistics.ScalarPValue
@[expose] public section

namespace Stochastic.PowerTailPValue
open MeasureTheory Numeric

/-- The computed tail envelope is antitone in its single score statistic. -/
theorem rational_antitone (N m : Nat) (C : ℚ) (hC : 0 < C) : Antitone (rational N m C) := by
  intro a b hab
  by_cases ha : a ≤ N
  · unfold rational
    rw [ite_eq_left ha]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  · have hb : ¬b ≤ N := not_le.mpr ((lt_of_not_ge ha).trans_le hab)
    unfold rational
    rw [ite_eq_right ha,ite_eq_right hb]
    apply min_le_min_left
    exact div_le_div_of_nonneg_left hC.le
      (pow_pos (sub_pos.mpr (lt_of_not_ge ha)) _)
      (pow_le_pow_left₀ (sub_pos.mpr (lt_of_not_ge ha)).le (sub_le_sub_right hab _) _)

theorem cast_rational_antitone (N m : Nat) (C : ℚ) (hC : 0 < C) :
    Antitone (fun score : ℚ => (rational N m C score : ℝ)) := by
  intro a b hab
  change (rational N m C b : ℝ) ≤ (rational N m C a : ℝ)
  exact_mod_cast rational_antitone N m C hC hab

theorem raw_calibrated {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (program : Program Ω) (N m : Nat) (C : ℚ) (hC : 0 < C) (score : Ω → ℚ) (hscore : Measurable score)
    (centered : Ω → ℝ) (center : ∀ value, (score value:ℝ)-(N:ℝ) ≤ centered value)
    (moment : program.expect (fun value => centered value^(2*m)) ≤ (C:ℝ))
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    program.law.toOuterMeasure {value | (rational N m C (score value):ℝ) ≤ alpha} ≤ ENNReal.ofReal alpha := by
  have hm : MeasurableSet {value | (rational N m C (score value):ℝ) ≤ alpha} :=
    measurableSet_le ((Measurable.of_discrete (f := fun s : ℚ => (rational N m C s:ℝ))).comp hscore) measurable_const
  have h := calibrated_real program N m C hC score centered center
    (fun value => (rational N m C (score value):ℝ)) (fun _ => le_rfl) moment alpha h0 h1 hm
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hm,← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h

end Stochastic.PowerTailPValue
