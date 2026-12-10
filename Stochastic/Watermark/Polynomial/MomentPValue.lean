-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Score.Mean
public import Stochastic.Statistics.FiniteMomentTail
@[expose] public section

namespace Stochastic.WatermarkMomentPValue
open MeasureTheory Numeric

/-- A positive computable moment envelope for a nonempty bounded-score vector. -/
def bound (N m : Nat) : ℚ := 2*(6*(m : ℚ))^m*((N : ℚ)*1024)^m

theorem bound_positive (N m : Nat) (hN : 0 < N) : 0 < bound N m := by
  unfold bound
  by_cases hm : m = 0
  · simp only [hm,pow_zero,mul_one]; norm_num
  · have hm' : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hN' : (0 : ℚ) < N := by exact_mod_cast hN
    positivity

def rational (N m : Nat) (score : ℚ) : ℚ :=
  if score ≤ N then 1 else min 1 (bound N m/(score-N)^(2*m))

theorem rational_nonnegative (N m : Nat) (hN : 0 < N) (score : ℚ) :
    0 ≤ rational N m score := by
  unfold rational
  split_ifs with h
  · norm_num
  · exact le_min (by norm_num) (div_nonneg (bound_positive N m hN).le
      (pow_nonneg (sub_pos.mpr (lt_of_not_ge h)).le _))

theorem rational_le_one (N m : Nat) (score : ℚ) : rational N m score ≤ 1 := by
  unfold rational
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

def input (N m : Nat) (hN : 0 < N) (score : ℚ) : UnitFloatUp.Input :=
  ⟨rational N m score,rational_nonnegative N m hN score,rational_le_one N m score⟩

def native (N m : Nat) (hN : 0 < N) (score : ℚ) : Float :=
  UnitFloatUp.native (input N m hN score)

theorem native_finite (N m : Nat) (hN : 0 < N) (score : ℚ) :
    (native N m hN score).isFinite = true := UnitFloatUp.finite _

theorem native_conservative (N m : Nat) (hN : 0 < N) (score : ℚ) :
    (rational N m score : ℝ) ≤ IEEE.real (native N m hN score) := by
  simpa only [input,native] using! UnitFloatUp.real_conservative (input N m hN score)

/-- A finite-program moment bound yields calibration of the actual upward
rounded p-value. The indicator proof includes alpha=0 without root extraction. -/
theorem calibrated_real {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (program : Program Ω) (N m : Nat) (hN : 0 < N) (score : Ω → ℚ) (centered : Ω → ℝ)
    (center : ∀ value, (score value : ℝ)-(N : ℝ) ≤ centered value)
    (moment : program.expect (fun value => centered value^(2*m)) ≤ (bound N m : ℝ))
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1)
    (hset : MeasurableSet {value | IEEE.real (native N m hN (score value)) ≤ alpha}) :
    program.law.toMeasure.real {value | IEEE.real (native N m hN (score value)) ≤ alpha} ≤ alpha := by
  by_cases ha : alpha = 1
  · rw [ha]
    exact measureReal_le_one
  have ha' : alpha < 1 := lt_of_le_of_ne h1 ha
  let event := {value | IEEE.real (native N m hN (score value)) ≤ alpha}
  let bad : Ω → ℝ := event.indicator (fun _ => 1)
  have he : program.expect bad = program.law.toMeasure.real event := by
    rw [Program.expect_eq_integral,integral_indicator_const (1 : ℝ) hset]
    simp only [smul_eq_mul,mul_one,event]
  have point (value : Ω) : (bound N m : ℝ)*bad value ≤ alpha*centered value^(2*m) := by
    by_cases accepted : value ∈ event
    · have hp : (rational N m (score value) : ℝ) ≤ alpha :=
        (native_conservative N m hN (score value)).trans accepted
      have hs : (N : ℚ) < score value := by
        by_contra h
        have hr : rational N m (score value) = 1 := by
          unfold rational
          rw [ite_eq_left (le_of_not_gt h)]
        rw [hr,Rat.cast_one] at hp
        linarith
      have hd : (0 : ℚ) < score value-N := sub_pos.mpr hs
      have hsr : (N : ℝ) < (score value : ℝ) := by exact_mod_cast hs
      have hc : 0 ≤ centered value := (sub_pos.mpr hsr).le.trans (center value)
      have hq : (bound N m : ℝ) ≤ alpha*((score value : ℝ)-(N : ℝ))^(2*m) := by
        unfold rational at hp
        rw [ite_eq_right (not_le.mpr hs),Rat.cast_min,Rat.cast_one,Rat.cast_div,Rat.cast_pow,Rat.cast_sub,Rat.cast_natCast] at hp
        have hf : (bound N m : ℝ)/((score value : ℝ)-(N : ℝ))^(2*m) ≤ alpha := by
          rcases min_le_iff.mp hp with h | h
          · linarith
          · exact h
        exact (div_le_iff₀ (pow_pos (sub_pos.mpr hsr) _)).mp hf
      dsimp only [bad]
      rw [Set.indicator_of_mem accepted,mul_one]
      exact hq.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_pos.mpr hsr).le (center value) _) h0)
    · dsimp only [bad]
      rw [Set.indicator_of_notMem accepted,mul_zero]
      exact mul_nonneg h0 (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  have h := program.expect_mono point
  rw [Program.expect_mul,Program.expect_mul,he] at h
  have hm := mul_le_mul_of_nonneg_left moment h0
  have hp : (0 : ℝ) < (bound N m : ℝ) := by exact_mod_cast bound_positive N m hN
  exact (le_of_mul_le_mul_left ((h.trans hm).trans_eq (mul_comm alpha _)) hp)

end Stochastic.WatermarkMomentPValue
