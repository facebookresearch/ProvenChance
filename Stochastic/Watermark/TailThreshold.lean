-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.PValue
public import Stochastic.Watermark.Numeric.UnitFloatUpOrder
@[expose] public section

namespace Stochastic.WatermarkThreshold
open MeasureTheory
open Numeric
open scoped ENNReal

def threshold (n : Nat) : ℚ := 2*((n : ℚ)+1)

theorem threshold_nonnegative (n : Nat) : 0 ≤ threshold n := by unfold threshold; positivity

theorem threshold_bounded {n : Nat} (plan : WatermarkPValue.Plan n) : threshold n ≤ 2^18 := by
  have hc : (n : ℚ)+1 ≤ 4096 := by exact_mod_cast plan.count_limit
  unfold threshold
  norm_num only [show (2 : ℚ)^18 = 262144 by norm_num]
  linarith

def cap (n : Nat) : ℚ :=
  let x := threshold n
  IntegerGammaBounds.upperTail n x 18 (WatermarkPValue.precision x)

theorem cap_nonnegative (n : Nat) : 0 ≤ cap n :=
  IntegerGammaBounds.upperTail_nonnegative n (threshold n) 18
    (WatermarkPValue.precision (threshold n)) (threshold_nonnegative n)

/-- The fixed shape threshold gives a reusable upper-tail cap. The actual score
and its rational p-value are each evaluated once before binary64 rounding. -/
def rational {n : Nat} (_plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) : ℚ :=
  let x := WatermarkPValue.score words
  let base := IntegerGammaBounds.upperTail n x 18 (WatermarkPValue.precision x)
  if threshold n ≤ x then min base (cap n) else base

theorem rational_nonnegative {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) : 0 ≤ rational plan words := by
  unfold rational
  dsimp only
  split_ifs
  · exact le_min (IntegerGammaBounds.upperTail_nonnegative _ _ _ _ (WatermarkPValue.score_nonnegative words))
      (cap_nonnegative n)
  · exact IntegerGammaBounds.upperTail_nonnegative _ _ _ _ (WatermarkPValue.score_nonnegative words)

theorem rational_le_one {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) : rational plan words ≤ 1 := by
  unfold rational
  dsimp only
  split_ifs
  · exact (min_le_left _ _).trans (IntegerGammaBounds.upperTail_le_one _ _ _ _)
  · exact IntegerGammaBounds.upperTail_le_one _ _ _ _

theorem rational_sound {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) :
    IntegerGammaCalibration.tail n (WatermarkPValue.score words) ≤ (rational plan words : ℝ) := by
  have hb := IntegerGammaBounds.upperTail_sound n (WatermarkPValue.score words) 18
    (WatermarkPValue.precision (WatermarkPValue.score words))
    (WatermarkPValue.score_nonnegative words) (WatermarkPValue.score_bounded plan words)
  have hc := IntegerGammaBounds.upperTail_sound n (threshold n) 18 (WatermarkPValue.precision (threshold n))
    (threshold_nonnegative n) (threshold_bounded plan)
  unfold rational
  dsimp only
  split_ifs with ht
  · rw [Rat.cast_min]
    refine le_min hb ((measureReal_mono ?_).trans hc)
    have hr : (threshold n : ℝ) ≤ (WatermarkPValue.score words : ℝ) := by exact_mod_cast ht
    exact fun _ h => hr.trans_lt h
  · exact hb

def input {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) : UnitFloatUp.Input :=
  ⟨rational plan words,rational_nonnegative plan words,rational_le_one plan words⟩

def native {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) : Float := UnitFloatUp.native (input plan words)

theorem native_finite {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) : (native plan words).isFinite = true := UnitFloatUp.finite _

theorem native_conservative {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) :
    IntegerGammaCalibration.tail n (WatermarkPValue.score words) ≤ IEEE.real (native plan words) :=
  (rational_sound plan words).trans (UnitFloatUp.real_conservative (input plan words))

theorem calibrated {n : Nat} (plan : WatermarkPValue.Plan n)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    WatermarkPValue.wordSource {words | IEEE.real (native plan (fun i : Fin (n+1) => words i.val)) ≤ alpha} ≤
      ENNReal.ofReal alpha :=
  WatermarkPValue.conservative_calibrated (native plan) (native_conservative plan) alpha h0 h1

end Stochastic.WatermarkThreshold
