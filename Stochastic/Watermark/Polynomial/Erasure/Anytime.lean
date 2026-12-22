-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.Erasure.FixedKey
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

namespace Stochastic.WatermarkPolynomial.Erasure.Anytime
open MeasureTheory Numeric
open scoped ENNReal

/-- An exact rational allocation of a total false-positive budget. The first
inspection receives half the budget. Invalid and no-evidence inspections also
advance the schedule, so they cannot cause the same allocation to be reused. -/
def level (alpha : ℚ) (n : Nat) : ℚ := alpha / 2 / 2 ^ n

theorem level_nonnegative (alpha : ℚ) (nonnegative : 0 ≤ alpha) (n : Nat) :
    0 ≤ level alpha n :=
  div_nonneg (div_nonneg nonnegative (by norm_num)) (pow_nonneg (by norm_num) _)

theorem level_le (alpha : ℚ) (nonnegative : 0 ≤ alpha) (n : Nat) :
    level alpha n ≤ alpha := by
  apply (div_le_self (div_nonneg nonnegative (by norm_num))
    (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))).trans
  exact div_le_self nonnegative (by norm_num)

theorem cast_level (alpha : ℚ) (n : Nat) :
    (level alpha n : ℝ) = (alpha : ℝ) / 2 / 2 ^ n := by
  simp only [level, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow]

theorem sum_levels (alpha : ℚ) (nonnegative : 0 ≤ alpha) :
    (∑' n, ENNReal.ofReal (level alpha n : ℝ)) = ENNReal.ofReal (alpha : ℝ) := by
  simp_rw [cast_level]
  rw [← ENNReal.ofReal_tsum_of_nonneg]
  · rw [tsum_geometric_two']
  · intro n
    exact div_nonneg (div_nonneg (by exact_mod_cast nonnegative) (by norm_num))
      (pow_nonneg (by norm_num) _)
  · exact summable_geometric_two' (alpha : ℝ)

/-- Compare decoded stored bits to the rational level. NaN, infinity, missing
reports and no-evidence reports never reject. No rounded threshold is used. -/
def rejects (threshold : ℚ) (report : Option Report) : Bool :=
  match report with
  | none => false
  | some result =>
    match result.pvalue with
    | none => false
    | some output =>
      match rationalValue output with
      | none => false
      | some p => decide (p ≤ threshold)

theorem rejects_sound (threshold : ℚ) (report : Option Report)
    (rejected : rejects threshold report = true) :
    ∃ result output, report = some result ∧ result.pvalue = some output ∧
      IEEE.real output ≤ (threshold : ℝ) := by
  cases report with
  | none => simp [rejects] at rejected
  | some result =>
    cases output : result.pvalue with
    | none => simp [rejects, output] at rejected
    | some value =>
      cases decoded : rationalValue value with
      | none => simp [rejects, output, decoded] at rejected
      | some p =>
        have comparison : p ≤ threshold := by simpa [rejects, output, decoded] using rejected
        refine ⟨result, value, rfl, output, ?_⟩
        rw [IEEE.real_of_decode decoded]
        exact_mod_cast comparison

/-- The same key and budget are retained throughout an inspection stream.
The alarm is latched; the last report preserves invalid/no-evidence outcomes. -/
structure State (W : Nat) where
  alpha : ℚ
  key : EntropyVector.Words W
  next : Nat
  alarm : Bool
  capital : ℚ
  lastReport : Option Report

def initial {W : Nat} (alpha : ℚ) (key : EntropyVector.Words W) : State W :=
  ⟨alpha, key, 0, false, 0, none⟩

def start {W : Nat} (alpha : ℚ) (key : EntropyVector.Words W) : Option (State W) :=
  if 0 < alpha ∧ alpha ≤ 1 then some (initial alpha key) else none

def State.step {W : Nat} (state : State W)
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (tokens : List UInt32) (m : Nat) : State W :=
  let report := evaluateTokens registry window tokens W m state.key
  let rejected := rejects (level state.alpha state.next) report
  { alpha := state.alpha, key := state.key, next := state.next + 1,
    alarm := state.alarm || rejected,
    capital := state.capital + if rejected then 1 / state.alpha else 0,
    lastReport := report }

/-- Execute the first n texts of a stream fixed before key sampling. The
client may decide how many to inspect after observing previous reports. -/
def scan (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat)
    (alpha : ℚ) (key : EntropyVector.Words W) : Nat → State W
  | 0 => initial alpha key
  | n + 1 => (scan registry window texts W m alpha key n).step registry window (texts n) m

theorem scan_fields (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat)
    (alpha : ℚ) (key : EntropyVector.Words W) (n : Nat) :
    (scan registry window texts W m alpha key n).alpha = alpha ∧
    (scan registry window texts W m alpha key n).key = key ∧
    (scan registry window texts W m alpha key n).next = n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih => simpa only [scan, State.step] using ⟨ih.1, ih.2.1, congrArg (· + 1) ih.2.2⟩

theorem scan_alarm_iff (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat)
    (alpha : ℚ) (key : EntropyVector.Words W) (n : Nat) :
    (scan registry window texts W m alpha key n).alarm = true ↔
      ∃ i < n, rejects (level alpha i) (evaluateTokens registry window (texts i) W m key) = true := by
  induction n with
  | zero => simp [scan, initial]
  | succ n ih =>
    have fields := scan_fields registry window texts W m alpha key n
    simp only [scan, State.step, fields.1, fields.2.1, fields.2.2, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, bound, rejected⟩ | rejected)
      · exact ⟨i, Nat.lt_trans bound (Nat.lt_succ_self n), rejected⟩
      · exact ⟨n, Nat.lt_succ_self n, rejected⟩
    · rintro ⟨i, bound, rejected⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp bound) with before | same
      · exact Or.inl ⟨i, before, rejected⟩
      · exact Or.inr (same ▸ rejected)

/-- Simultaneous calibration at every inspection time, over one shared key.
There is no independence premise on the texts or their scores. The entire
text stream is fixed outside the key probability space. -/
theorem ever_alarm (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat)
    (alpha : ℚ) (nonnegative : 0 ≤ alpha) (upper : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toOuterMeasure
      {key | ∃ n, (scan registry window texts W m alpha key n).alarm = true} ≤
        ENNReal.ofReal (alpha : ℝ) := by
  let events : Nat → Set (EntropyVector.Words W) := fun i => {key | ∃ report output,
    evaluateTokens registry window (texts i) W m key = some report ∧
      report.pvalue = some output ∧ IEEE.real output ≤ (level alpha i : ℝ)}
  have each (i : Nat) : (EntropyVector.seedProgram W).law.toOuterMeasure (events i) ≤
      ENNReal.ofReal (level alpha i : ℝ) :=
    evaluateTokens_calibrated registry window (texts i) W m _
      (by exact_mod_cast level_nonnegative alpha nonnegative i)
      (by exact_mod_cast (level_le alpha nonnegative i).trans upper)
  calc
    _ ≤ (EntropyVector.seedProgram W).law.toOuterMeasure (⋃ i, events i) := by
      apply measure_mono
      rintro key ⟨n, alarm⟩
      obtain ⟨i, _, rejected⟩ := (scan_alarm_iff registry window texts W m alpha key n).mp alarm
      exact Set.mem_iUnion.mpr ⟨i, rejects_sound _ _ rejected⟩
    _ ≤ ∑' i, (EntropyVector.seedProgram W).law.toOuterMeasure (events i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (level alpha i : ℝ) := tsum_le_tsum each
    _ = _ := sum_levels alpha nonnegative

/-- A client may choose the stopping index using the observed key-dependent
reports. This is a subevent of the simultaneous bound, so optional inspection
does not require an independence or a stopping-time side condition. -/
theorem stopped_alarm (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat)
    (alpha : ℚ) (nonnegative : 0 ≤ alpha) (upper : alpha ≤ 1)
    (stop : EntropyVector.Words W → Nat) :
    (EntropyVector.seedProgram W).law.toOuterMeasure
      {key | (scan registry window texts W m alpha key (stop key)).alarm = true} ≤
        ENNReal.ofReal (alpha : ℝ) := by
  have subset : {key | (scan registry window texts W m alpha key (stop key)).alarm = true} ⊆
      {key | ∃ n, (scan registry window texts W m alpha key n).alarm = true} :=
    fun key rejected => ⟨stop key, rejected⟩
  exact (measure_mono subset).trans (ever_alarm registry window texts W m alpha nonnegative upper)

end Stochastic.WatermarkPolynomial.Erasure.Anytime
