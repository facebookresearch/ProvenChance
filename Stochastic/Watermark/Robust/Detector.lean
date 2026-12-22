-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Robust.Writer
public import Stochastic.Watermark.Robust.Score
public import Stochastic.Statistics.PowerTailPValue
@[expose] public section

namespace Stochastic.WatermarkRobust
open MeasureTheory
open scoped BigOperators ENNReal

/-- A public vocabulary of eight token candidates at each writer position.
Unknown token identifiers are erased, and repeated identifiers count once. -/
def known (N : Nat) (token : Token) : Prop := token.val < N*8

instance (N : Nat) : DecidablePred (known N) :=
  fun token => inferInstanceAs (Decidable (token.val < N*8))

def retained (N : Nat) (tokens : List Token) : Finset Token := WatermarkEdits.admitted (known N) tokens

def score {W : Nat} (N : Nat) (key : EntropyVector.Words W) (tokens : List Token) : ℚ :=
  WatermarkEdits.score (known N) (fun token => FiniteBernoulli.value (bit key token)) tokens

def raw {W : Nat} (points : Finset Token) (key : EntropyVector.Words W) : ℚ :=
  PowerTailPValue.rational points.card 1 points.card
    (2 * ∑ point ∈ points, FiniteBernoulli.value (bit key point))

private noncomputable def enumeration (points : Finset Token) : points ≃ Fin points.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe points)

private noncomputable def enumerate (points : Finset Token) : Fin points.card → Token :=
  fun i => ((enumeration points).symm i).val

private theorem enumerate_injective (points : Finset Token) : Function.Injective (enumerate points) :=
  Subtype.val_injective.comp (enumeration points).symm.injective

private theorem count_enumeration {W : Nat} (points : Finset Token) (key : EntropyVector.Words W) :
    FiniteBernoulli.count (fun i => bit key (enumerate points i)) =
      ∑ point ∈ points, FiniteBernoulli.value (bit key point) := by
  exact ((enumeration points).symm.sum_comp (fun point : points =>
    FiniteBernoulli.value (bit key point.val))).trans
      (Finset.sum_coe_sort points (fun point => FiniteBernoulli.value (bit key point)))

private theorem doubled_second_moment {W : Nat} (positive : 0 < W)
    (field_budget : W*2 ≤ BinaryGenerator.cardinal) (points : Finset Token) :
    (EntropyVector.seedProgram W).expect (fun key =>
      (2*(∑ point ∈ points, FiniteBernoulli.value (bit key point) : ℚ) - points.card : ℝ)^2) =
        points.card := by
  have identity (key : EntropyVector.Words W) :
      (2*(∑ point ∈ points, FiniteBernoulli.value (bit key point) : ℚ) - points.card : ℝ) =
        2*FiniteBernoulli.centeredCount (fun i key => bit key (enumerate points i)) (1/2) key := by
    rw [FiniteBernoulli.centeredCount_eq, count_enumeration]
    push_cast
    ring
  have squared : (fun key : EntropyVector.Words W =>
      (2*(∑ point ∈ points, FiniteBernoulli.value (bit key point) : ℚ) - points.card : ℝ)^2) =
      fun key => 4*FiniteBernoulli.centeredCount (fun i key => bit key (enumerate points i)) (1/2) key^2 := by
    funext key
    rw [identity]
    ring
  rw [squared, Program.expect_mul, null_second_moment positive field_budget _ (enumerate_injective points)]
  ring

/-- Exact rational p-value calibration for the actual deduplicated statistic.
The token set is fixed outside the key probability space. -/
theorem raw_calibrated {W : Nat} (positive : 0 < W)
    (field_budget : W*2 ≤ BinaryGenerator.cardinal) (points : Finset Token)
    (evidence : 0 < points.card) (alpha : ℝ) (nonnegative : 0 ≤ alpha) (upper : alpha ≤ 1) :
    (EntropyVector.seedProgram W).law.toMeasure.real {key | (raw points key : ℝ) ≤ alpha} ≤ alpha := by
  let statistic (key : EntropyVector.Words W) : ℚ :=
    2 * ∑ point ∈ points, FiniteBernoulli.value (bit key point)
  let centered (key : EntropyVector.Words W) : ℝ := (statistic key : ℝ) - points.card
  let : Finite (EntropyVector.Words W) := PolynomialBlocks.finite_words W
  exact PowerTailPValue.calibrated_real (EntropyVector.seedProgram W) points.card 1 points.card
    (by exact_mod_cast evidence) statistic centered (fun _ => le_rfl)
    (fun key => (raw points key : ℝ)) (fun _ => le_rfl)
    (by simpa only [centered, statistic, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Nat.mul_one] using
      (doubled_second_moment positive field_budget points).le)
    alpha nonnegative upper (measurableSet_le (measurable_of_finite _) measurable_const)

structure Report where
  registeredCount : Nat
  distinctCount : Nat
  erasedCount : Nat
  score : ℚ
  pvalue : Option ℚ
  deriving Repr

def report {W : Nat} (N : Nat) (tokens : List Token) (key : EntropyVector.Words W) : Report :=
  let kept := tokens.filter (fun token => decide (known N token))
  let points := retained N tokens
  { registeredCount := kept.length, distinctCount := points.card,
    erasedCount := tokens.length - kept.length, score := score N key tokens,
    pvalue := if 0 < points.card then some (raw points key) else none }

/-- Checked text limits precede every key computation. The detector uses an
eight-word polynomial key, giving the writer the required 16-wise word law. -/
def evaluate (N : Nat) (tokens : List Token) (key : EntropyVector.Words 8) : Option Report :=
  if 0 < N ∧ N ≤ 4096 ∧ tokens.length ≤ 4096 then some (report N tokens key) else none

def evaluateTokens (N : Nat) (tokens : List UInt32) (key : EntropyVector.Words 8) : Option Report :=
  evaluate N (tokens.map UInt32.toFin) key

/-- Every valid or invalid fixed text is calibrated over the shared key law.
An empty/all-erased text has no p-value and cannot reject. -/
theorem evaluate_calibrated (N : Nat) (tokens : List Token)
    (alpha : ℝ) (nonnegative : 0 ≤ alpha) (upper : alpha ≤ 1) :
    (EntropyVector.seedProgram 8).law.toMeasure.real {key | ∃ result p,
      evaluate N tokens key = some result ∧ result.pvalue = some p ∧ (p : ℝ) ≤ alpha} ≤ alpha := by
  by_cases valid : 0 < N ∧ N ≤ 4096 ∧ tokens.length ≤ 4096
  · by_cases evidence : 0 < (retained N tokens).card
    · have event : {key | ∃ result p, evaluate N tokens key = some result ∧
          result.pvalue = some p ∧ (p : ℝ) ≤ alpha} =
          {key : EntropyVector.Words 8 | (raw (retained N tokens) key : ℝ) ≤ alpha} := by
        ext key
        simp [evaluate, valid, report, evidence]
      rw [event]
      exact raw_calibrated (by decide) (by decide) _ evidence alpha nonnegative upper
    · have event : {key | ∃ result p, evaluate N tokens key = some result ∧
          result.pvalue = some p ∧ (p : ℝ) ≤ alpha} = (∅ : Set (EntropyVector.Words 8)) := by
        ext key
        simp [evaluate, valid, report, evidence]
      rw [event, measureReal_empty]
      exact nonnegative
  · have event : {key | ∃ result p, evaluate N tokens key = some result ∧
        result.pvalue = some p ∧ (p : ℝ) ≤ alpha} = (∅ : Set (EntropyVector.Words 8)) := by
      ext key
      simp [evaluate, valid]
    rw [event, measureReal_empty]
    exact nonnegative

theorem score_edit_bound {W : Nat} (N : Nat) (key : EntropyVector.Words W)
    {left right : List Token} {cost : Nat} (alignment : WatermarkEdits.Alignment left right cost) :
    score N key left ≤ score N key right + cost := by
  simpa only [score, one_mul] using alignment.score_le (known N)
    (fun token => FiniteBernoulli.value (bit key token))
    (fun token => FiniteBernoulli.value_nonnegative _) 1 (by norm_num)
    (fun token => FiniteBernoulli.value_le_one _)

end Stochastic.WatermarkRobust
