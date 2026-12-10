-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.BinomialCDF
public import Stochastic.IID

@[expose] public section

namespace Stochastic.BinomialTrials

open MeasureTheory
open scoped ENNReal BigOperators

/-- Repeat the actual Boolean program with fresh draws and retain its
failure count. The output type itself proves the count is in 0..n. -/
def program : (n : Nat) → Program Bool → Program (Fin (n+1))
  | 0, _ => .pure 0
  | n+1, trial => trial.bind (fun bit => (program n trial).map
      (fun count => if bit then count.succ else count.castSucc))

noncomputable def probability (trial : Program Bool) : ℝ := (trial.law true).toReal

noncomputable def outerCDF (n s : Nat) (trial : Program Bool) : ENNReal :=
  (program n trial).law.toOuterMeasure {count | count.val ≤ s}

noncomputable def cumulative (n s : Nat) (trial : Program Bool) : ℝ := (outerCDF n s trial).toReal

theorem false_probability (trial : Program Bool) :
    (trial.law false).toReal = 1-probability trial := by
  have h := trial.law.tsum_coe
  simp only [tsum_fintype, Fintype.sum_bool] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (trial.law.apply_ne_top _) (trial.law.apply_ne_top _), ENNReal.toReal_one] at hr
  unfold probability
  linarith

theorem probability_bounds (trial : Program Bool) :
    0 ≤ probability trial ∧ probability trial ≤ 1 := by
  have hf := ENNReal.toReal_nonneg (a := trial.law false)
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [false_probability] at hf
  linarith

theorem outerCDF_le_one (n s : Nat) (trial : Program Bool) : outerCDF n s trial ≤ 1 := by
  have h := PMF.toOuterMeasure_apply_le_toMeasure_apply (program n trial).law {count | count.val ≤ s}
  exact h.trans ((measure_mono (Set.subset_univ _)).trans_eq (measure_univ))

theorem outerCDF_ne_top (n s : Nat) (trial : Program Bool) : outerCDF n s trial ≠ ∞ :=
  ne_of_lt ((outerCDF_le_one n s trial).trans_lt (by simp))

theorem outerCDF_zero (s : Nat) (trial : Program Bool) : outerCDF 0 s trial = 1 := by
  simp [outerCDF, program]

theorem preimage_castSucc (n s : Nat) :
    (fun count : Fin (n+1) => count.castSucc) ⁻¹' {count : Fin (n+2) | count.val ≤ s} =
      {count : Fin (n+1) | count.val ≤ s} := by
  rfl

theorem preimage_succ (n s : Nat) :
    (fun count : Fin (n+1) => count.succ) ⁻¹' {count : Fin (n+2) | count.val ≤ s+1} =
      {count : Fin (n+1) | count.val ≤ s} := by
  ext count
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_succ]
  omega

theorem preimage_succ_zero (n : Nat) :
    (fun count : Fin (n+1) => count.succ) ⁻¹' {count : Fin (n+2) | count.val ≤ 0} = ∅ := by
  ext count
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_succ, Set.mem_empty_iff_false, iff_false]
  omega

theorem outerCDF_succ_zero (n : Nat) (trial : Program Bool) :
    outerCDF (n+1) 0 trial = trial.law false * outerCDF n 0 trial := by
  simp only [outerCDF, program, Program.law_bind, PMF.toOuterMeasure_bind_apply,
    tsum_fintype, Fintype.sum_bool, Program.law_map, PMF.toOuterMeasure_map_apply,
    Bool.false_eq_true, ↓reduceIte, preimage_castSucc, preimage_succ_zero]
  simp

theorem outerCDF_succ (n s : Nat) (trial : Program Bool) :
    outerCDF (n+1) (s+1) trial = trial.law false * outerCDF n (s+1) trial +
      trial.law true * outerCDF n s trial := by
  simp only [outerCDF, program, Program.law_bind, PMF.toOuterMeasure_bind_apply,
    tsum_fintype, Fintype.sum_bool, Program.law_map, PMF.toOuterMeasure_map_apply,
    Bool.false_eq_true, ↓reduceIte, preimage_castSucc, preimage_succ]
  ring

/-- The exact binomial recurrence is the law of repeatedly running the
supplied program; it is not an additional IID-law premise. -/
theorem cumulative_recurrence (n s : Nat) (trial : Program Bool) :
    cumulative n s trial = BinomialCDF.recurrence n s (probability trial) := by
  induction n generalizing s with
  | zero => simp only [cumulative, outerCDF_zero, ENNReal.toReal_one, BinomialCDF.recurrence]
  | succ n ih =>
      cases s with
      | zero =>
          simp only [cumulative, outerCDF_succ_zero, ENNReal.toReal_mul, false_probability,
            BinomialCDF.recurrence]
          rw [show (outerCDF n 0 trial).toReal =
            BinomialCDF.recurrence n 0 (probability trial) from ih 0]
      | succ s =>
          unfold cumulative
          rw [outerCDF_succ, ENNReal.toReal_add
            (ENNReal.mul_ne_top (trial.law.apply_ne_top _) (outerCDF_ne_top _ _ _))
            (ENNReal.mul_ne_top (trial.law.apply_ne_top _) (outerCDF_ne_top _ _ _))]
          simp only [ENNReal.toReal_mul, false_probability, BinomialCDF.recurrence]
          rw [show (outerCDF n (s+1) trial).toReal =
            BinomialCDF.recurrence n (s+1) (probability trial) from ih (s+1),
            show (outerCDF n s trial).toReal =
            BinomialCDF.recurrence n s (probability trial) from ih s]
          rfl

theorem cumulative_measure (n : Nat) (trial : Program Bool) (score : Fin (n+1)) :
    DiscreteCalibration.cumulative (program n trial).law.toMeasure score = cumulative n score.val trial := by
  unfold DiscreteCalibration.cumulative cumulative outerCDF
  unfold Measure.real
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete)]
  rfl

/-- This calibration applies to the count of any terminating finite
randomized Boolean algorithm, with all discreteness handled conservatively. -/
theorem calibrated (n : Nat) (trial : Program Bool) (level : ℝ) (hlevel : 0 ≤ level) :
    (program n trial).law.toMeasure.real {score |
      BinomialCDF.recurrence n score.val (probability trial) ≤ level} ≤ level := by
  have h := DiscreteCalibration.lower_tail (program n trial).law.toMeasure level hlevel
  simpa only [cumulative_measure, cumulative_recurrence] using h

end Stochastic.BinomialTrials
