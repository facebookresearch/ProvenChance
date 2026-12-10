-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Score.Dyadic
public import Stochastic.Watermark.Score.Calibration
public import Stochastic.Watermark.TailThreshold
public import Stochastic.Watermark.Score.BisectionPrecision
@[expose] public section

namespace Stochastic.WatermarkBoundedKernel
open MeasureTheory
open Numeric
open scoped BigOperators ENNReal

def score {n : Nat} (words : Fin (n+1) → WatermarkScore.Word) : ℚ :=
  ∑ i, WatermarkBoundedLogScore.lower (words i)

theorem lower_le_32 (word : WatermarkScore.Word) : WatermarkBoundedLogScore.lower word ≤ (32 : ℚ) := by
  have h := (WatermarkBoundedLogScore.lower_sound word).trans (WatermarkScorePrecision.quantile_le_32 word)
  exact_mod_cast h

theorem score_nonnegative {n : Nat} (words : Fin (n+1) → WatermarkScore.Word) : 0 ≤ score words :=
  Finset.sum_nonneg (fun i _ => WatermarkBoundedLogScore.lower_nonnegative (words i))

theorem score_bounded {n : Nat} (plan : WatermarkPValue.Plan n) (words : Fin (n+1) → WatermarkScore.Word) :
    score words ≤ 2^18 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (f := fun i : Fin (n+1) => WatermarkBoundedLogScore.lower (words i))
    (g := fun _ : Fin (n+1) => (32 : ℚ)) (fun i _ => lower_le_32 (words i))
  have hn : (n+1 : ℚ) ≤ 4096 := by exact_mod_cast plan.count_limit
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold score
  norm_num only [show (2 : ℚ)^18 = 262144 by norm_num]
  have hcast : ((n+1 : Nat) : ℚ) = (n+1 : ℚ) := by push_cast; rfl
  rw [hcast] at h
  linarith

def rational {n : Nat} (_plan : WatermarkPValue.Plan n) (words : Fin (n+1) → WatermarkScore.Word) : ℚ :=
  let x := score words
  let base := IntegerGammaBounds.upperTail n x 18 (WatermarkPValue.precision x)
  if WatermarkThreshold.threshold n ≤ x then min base (WatermarkThreshold.cap n) else base

theorem rational_nonnegative {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) : 0 ≤ rational plan words := by
  unfold rational
  dsimp only
  split_ifs
  · exact le_min (IntegerGammaBounds.upperTail_nonnegative _ _ _ _ (score_nonnegative words))
      (WatermarkThreshold.cap_nonnegative n)
  · exact IntegerGammaBounds.upperTail_nonnegative _ _ _ _ (score_nonnegative words)

theorem rational_le_one {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) : rational plan words ≤ 1 := by
  unfold rational
  dsimp only
  split_ifs
  · exact (min_le_left _ _).trans (IntegerGammaBounds.upperTail_le_one _ _ _ _)
  · exact IntegerGammaBounds.upperTail_le_one _ _ _ _

theorem rational_sound {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) :
    IntegerGammaCalibration.tail n (score words) ≤ (rational plan words : ℝ) := by
  have hb := IntegerGammaBounds.upperTail_sound n (score words) 18 (WatermarkPValue.precision (score words))
    (score_nonnegative words) (score_bounded plan words)
  have hc := IntegerGammaBounds.upperTail_sound n (WatermarkThreshold.threshold n) 18
    (WatermarkPValue.precision (WatermarkThreshold.threshold n))
    (WatermarkThreshold.threshold_nonnegative n) (WatermarkThreshold.threshold_bounded plan)
  unfold rational
  dsimp only
  split_ifs with ht
  · rw [Rat.cast_min]
    refine le_min hb ((measureReal_mono ?_).trans hc)
    have hr : (WatermarkThreshold.threshold n : ℝ) ≤ (score words : ℝ) := by exact_mod_cast ht
    exact fun _ h => hr.trans_lt h
  · exact hb

def input {n : Nat} (plan : WatermarkPValue.Plan n) (words : Fin (n+1) → WatermarkScore.Word) : UnitFloatUp.Input :=
  ⟨rational plan words,rational_nonnegative plan words,rational_le_one plan words⟩

def native {n : Nat} (plan : WatermarkPValue.Plan n) (words : Fin (n+1) → WatermarkScore.Word) : Float :=
  UnitFloatUp.native (input plan words)

theorem native_finite {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) : (native plan words).isFinite = true := UnitFloatUp.finite _

theorem native_conservative {n : Nat} (plan : WatermarkPValue.Plan n)
    (words : Fin (n+1) → WatermarkScore.Word) :
    IntegerGammaCalibration.tail n (score words) ≤ IEEE.real (native plan words) :=
  (rational_sound plan words).trans (UnitFloatUp.real_conservative (input plan words))

end Stochastic.WatermarkBoundedKernel
