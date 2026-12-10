-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Statistics.BinomialTrials
public import Stochastic.Statistics.BinomialInteger

@[expose] public section

/-! Exact rational bracketing of one-sided Clopper–Pearson upper endpoints.
Every comparison uses the proved binomial evaluator. Finite bisection returns
the conservative endpoint, with a proved interval width. Statistical coverage
is proved for the count of repeatedly running the supplied Boolean program. -/

namespace Stochastic.ClopperPearson

open MeasureTheory

structure Endpoints where
  lower : ℚ
  upper : ℚ
  deriving Repr, DecidableEq

def step (n s : Nat) (level : ℚ) (points : Endpoints) : Endpoints :=
  let mid := (points.lower+points.upper)/2
  if BinomialCDF.integerEvaluate n s mid < level then ⟨points.lower, mid⟩ else ⟨mid, points.upper⟩

def bisect : Nat → Nat → ℚ → Nat → Endpoints → Endpoints
  | _, _, _, 0, points => points
  | n, s, level, fuel+1, points => bisect n s level fuel (step n s level points)

structure Bracket (n s : Nat) (level : ℚ) (points : Endpoints) : Prop where
  lower_nonneg : 0 ≤ points.lower
  upper_le_one : points.upper ≤ 1
  ordered : points.lower ≤ points.upper
  lower_tail : level ≤ BinomialCDF.integerEvaluate n s points.lower
  upper_tail : BinomialCDF.integerEvaluate n s points.upper < level

theorem step_bracket (n s : Nat) (level : ℚ) (points : Endpoints)
    (h : Bracket n s level points) : Bracket n s level (step n s level points) := by
  by_cases hm : BinomialCDF.integerEvaluate n s ((points.lower+points.upper)/2) < level
  · simp only [step, hm, ↓reduceIte]
    exact ⟨h.lower_nonneg, by linarith [h.ordered, h.upper_le_one],
      by linarith [h.ordered], h.lower_tail, hm⟩
  · simp only [step, hm, ↓reduceIte]
    exact ⟨by linarith [h.lower_nonneg, h.ordered], h.upper_le_one,
      by linarith [h.ordered], le_of_not_gt hm, h.upper_tail⟩

theorem bisect_bracket (n s : Nat) (level : ℚ) (fuel : Nat) (points : Endpoints)
    (h : Bracket n s level points) : Bracket n s level (bisect n s level fuel points) := by
  induction fuel generalizing points with
  | zero => exact h
  | succ fuel ih => exact ih (step n s level points) (step_bracket n s level points h)

theorem step_width (n s : Nat) (level : ℚ) (points : Endpoints) :
    (step n s level points).upper - (step n s level points).lower = (points.upper-points.lower)/2 := by
  by_cases hm : BinomialCDF.integerEvaluate n s ((points.lower+points.upper)/2) < level <;>
    simp only [step, hm, ↓reduceIte] <;> ring

theorem bisect_width (n s : Nat) (level : ℚ) (fuel : Nat) (points : Endpoints) :
    (bisect n s level fuel points).upper - (bisect n s level fuel points).lower =
      (points.upper-points.lower)/(2 : ℚ)^fuel := by
  induction fuel generalizing points with
  | zero => simp only [bisect, pow_zero, div_one]
  | succ fuel ih =>
      rw [bisect, ih, step_width, pow_succ]
      simp only [div_div, mul_comm]

theorem initial_bracket (n s : Nat) (level : ℚ) (hlevel : 0 < level) (hlevel1 : level < 1)
    (hs : s < n) : Bracket n s level ⟨0,1⟩ := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [BinomialCDF.integerEvaluate_correct, BinomialCDF.recurrence_zero]
    exact hlevel1.le
  · rw [BinomialCDF.integerEvaluate_correct, BinomialCDF.recurrence_one, ite_eq_right (by omega)]
    exact hlevel

def interval (n s : Nat) (level : ℚ) (fuel : Nat) : Endpoints :=
  if s < n then bisect n s level fuel ⟨0,1⟩ else ⟨1,1⟩

def upper (n s : Nat) (level : ℚ) (fuel : Nat) : ℚ := (interval n s level fuel).upper

theorem interval_bracket (n s : Nat) (level : ℚ) (fuel : Nat)
    (hlevel : 0 < level) (hlevel1 : level < 1) (hs : s < n) :
    Bracket n s level (interval n s level fuel) := by
  rw [interval, ite_eq_left hs]
  exact bisect_bracket n s level fuel ⟨0,1⟩ (initial_bracket n s level hlevel hlevel1 hs)

theorem interval_width (n s : Nat) (level : ℚ) (fuel : Nat) (hs : s < n) :
    (interval n s level fuel).upper - (interval n s level fuel).lower = 1/(2 : ℚ)^fuel := by
  rw [interval, ite_eq_left hs, bisect_width]
  norm_num

theorem upper_bounds (n s : Nat) (level : ℚ) (fuel : Nat)
    (hlevel : 0 < level) (hlevel1 : level < 1) : 0 ≤ upper n s level fuel ∧ upper n s level fuel ≤ 1 := by
  by_cases hs : s < n
  · have h := interval_bracket n s level fuel hlevel hlevel1 hs
    exact ⟨h.lower_nonneg.trans h.ordered, h.upper_le_one⟩
  · simp only [upper, interval, hs, ↓reduceIte]
    norm_num

theorem upper_tail (n s : Nat) (level : ℚ) (fuel : Nat)
    (hlevel : 0 < level) (hlevel1 : level < 1) (hs : s < n) :
    BinomialCDF.integerEvaluate n s (upper n s level fuel) < level :=
  (interval_bracket n s level fuel hlevel hlevel1 hs).upper_tail

/-- One-sided coverage, including zero trials and the all-failures endpoint.
The failure probability is defined by the actual supplied program's law. -/
theorem coverage (n : Nat) (trial : Program Bool) (level : ℚ) (fuel : Nat)
    (hlevel : 0 < level) (hlevel1 : level < 1) :
    (BinomialTrials.program n trial).law.toMeasure.real {score |
      (upper n score.val level fuel : ℝ) < BinomialTrials.probability trial} ≤ (level : ℝ) := by
  have hsub : {score : Fin (n+1) |
      (upper n score.val level fuel : ℝ) < BinomialTrials.probability trial} ⊆
      {score | BinomialCDF.recurrence n score.val (BinomialTrials.probability trial) ≤ (level : ℝ)} := by
    intro score hbad
    change (upper n score.val level fuel : ℝ) < BinomialTrials.probability trial at hbad
    change BinomialCDF.recurrence n score.val (BinomialTrials.probability trial) ≤ (level : ℝ)
    by_cases hs : score.val < n
    · have hq := (upper_bounds n score.val level fuel hlevel hlevel1).1
      have htail := Rat.cast_lt (K := ℝ).mpr (upper_tail n score.val level fuel hlevel hlevel1 hs)
      rw [BinomialCDF.integerEvaluate_correct, BinomialCDF.recurrence_rat_cast] at htail
      exact (BinomialCDF.recurrence_antitone n score.val (Rat.cast_nonneg.mpr hq)
        (BinomialTrials.probability_bounds trial).2 hbad.le).trans htail.le
    · have he : upper n score.val level fuel = 1 := by
        simp only [upper, interval, hs, ↓reduceIte]
      rw [he, Rat.cast_one] at hbad
      exact False.elim (not_lt_of_ge (BinomialTrials.probability_bounds trial).2 hbad)
  exact (measureReal_mono hsub).trans
    (BinomialTrials.calibrated n trial (level : ℝ) (Rat.cast_nonneg.mpr hlevel.le))

def accepts (n s : Nat) (level epsilon : ℚ) (fuel : Nat) : Bool :=
  decide (upper n s level fuel ≤ epsilon)

theorem false_certification (n : Nat) (trial : Program Bool) (level epsilon : ℚ) (fuel : Nat)
    (hlevel : 0 < level) (hlevel1 : level < 1) :
    (BinomialTrials.program n trial).law.toMeasure.real {score |
      accepts n score.val level epsilon fuel = true ∧ (epsilon : ℝ) < BinomialTrials.probability trial} ≤
      (level : ℝ) := by
  apply (measureReal_mono (μ := (BinomialTrials.program n trial).law.toMeasure) ?_).trans
    (coverage n trial level fuel hlevel hlevel1)
  rintro score ⟨haccepted, hbad⟩
  have hbound := of_decide_eq_true haccepted
  exact (Rat.cast_le.mpr hbound).trans_lt hbad

end Stochastic.ClopperPearson
