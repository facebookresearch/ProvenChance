-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Robust.Detector
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

namespace Stochastic.WatermarkRobust
open MeasureTheory
open scoped BigOperators

theorem write_known {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (key : EntropyVector.Words W) (token : Token) (member : token ∈ write horizon key) : known N token := by
  rw [write_eq] at member
  obtain ⟨position, rfl⟩ := List.mem_ofFn.mp member
  exact (finProdFinEquiv (position,
    choose (blockBits (PolynomialBlocks.blocks N 4 horizon key position)))).isLt

theorem score_write {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (key : EntropyVector.Words W) :
    score N key (write horizon key) = ∑ position : Fin N,
      FiniteBernoulli.value (marked (PolynomialBlocks.blocks N 4 horizon key position)) := by
  unfold score WatermarkEdits.score WatermarkEdits.admitted
  rw [Finset.filter_eq_self.mpr (fun token member =>
    write_known horizon key token (List.mem_toFinset.mp member)),
    List.sum_toFinset _ (write_distinct horizon key), write_eq]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, write_marked]

theorem card_toFinset_le (tokens : List Token) : tokens.toFinset.card ≤ tokens.length := by
  induction tokens with
  | nil => simp
  | cons token tail ih =>
      simp only [List.toFinset_cons, List.length_cons]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)

theorem retained_count_le (N : Nat) (tokens : List Token) : (retained N tokens).card ≤ tokens.length :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_toFinset_le tokens)

theorem score_le_count {W : Nat} (N : Nat) (key : EntropyVector.Words W) (tokens : List Token) :
    score N key tokens ≤ (retained N tokens).card := by
  calc
    _ ≤ ∑ _token ∈ retained N tokens, (1 : ℚ) :=
      Finset.sum_le_sum (fun _ _ => FiniteBernoulli.value_le_one _)
    _ = _ := by simp

/-- A fixed detection threshold with exact rational comparison. The p-value
remains available in the report; missing evidence never produces an alarm. -/
def rejects (alpha : ℚ) (result : Option Report) : Bool :=
  match result with
  | none => false
  | some report => match report.pvalue with
    | none => false
    | some p => decide (p ≤ alpha)

theorem rejects_sound (alpha : ℚ) (result : Option Report) (accepted : rejects alpha result = true) :
    ∃ report p, result = some report ∧ report.pvalue = some p ∧ p ≤ alpha := by
  cases result with
  | none => simp [rejects] at accepted
  | some report =>
      cases evidence : report.pvalue with
      | none => simp [rejects, evidence] at accepted
      | some p => exact ⟨report, p, rfl, evidence, by simpa [rejects, evidence] using accepted⟩

theorem false_positive (N : Nat) (tokens : List Token)
    (alpha : ℚ) (nonnegative : 0 ≤ alpha) (upper : alpha ≤ 1) :
    (EntropyVector.seedProgram 8).law.toMeasure.real
      {key | rejects alpha (evaluate N tokens key) = true} ≤ (alpha : ℝ) := by
  apply (measureReal_mono ?_).trans
    (evaluate_calibrated N tokens alpha (by exact_mod_cast nonnegative) (by exact_mod_cast upper))
  intro key accepted
  obtain ⟨result, p, equation, evidence, comparison⟩ := rejects_sound alpha _ accepted
  exact ⟨result, p, equation, evidence, by exact_mod_cast comparison⟩

theorem threshold_pvalue (count : Nat) (count_limit : count ≤ 4096)
    (score : ℚ) (score_lower : 3500 ≤ score) :
    PowerTailPValue.rational count 1 count (2*score) ≤ 1/2048 := by
  have count_upper : (count : ℚ) ≤ 4096 := by exact_mod_cast count_limit
  have gap : (2904 : ℚ) ≤ 2*score-count := by linarith
  have positive : 0 < 2*score-(count : ℚ) := by linarith
  have square := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2904) gap 2
  unfold PowerTailPValue.rational
  rw [ite_eq_right (by linarith : ¬ 2*score ≤ (count : ℚ))]
  apply (min_le_right _ _).trans
  apply (div_le_iff₀ (pow_pos positive _)).mpr
  norm_num only [Nat.mul_one] at *
  nlinarith

theorem rejects_of_score (N : Nat) (tokens : List Token) (key : EntropyVector.Words 8)
    (valid : 0 < N ∧ N ≤ 4096 ∧ tokens.length ≤ 4096)
    (large : 3500 ≤ score N key tokens) : rejects (1/2048) (evaluate N tokens key) = true := by
  have count_limit := (retained_count_le N tokens).trans valid.2.2
  have nonempty : 0 < (retained N tokens).card := by
    have bound := score_le_count N key tokens
    by_contra empty
    have zero : (retained N tokens).card = 0 := by omega
    rw [zero, Nat.cast_zero] at bound
    linarith
  have pvalue := threshold_pvalue (retained N tokens).card count_limit (score N key tokens) large
  simp only [rejects, evaluate, ite_eq_left valid, report]
  rw [ite_eq_left nonempty]
  exact decide_eq_true pvalue

theorem edited_large {W N : Nat} (horizon : N*8 ≤ BinaryGenerator.cardinal)
    (key : EntropyVector.Words W) (tokens : List Token) (cost : Nat)
    (alignment : WatermarkEdits.Alignment (write horizon key) tokens cost)
    (cost_limit : cost ≤ 96) (large : 3596 ≤ score N key (write horizon key)) :
    3500 ≤ score N key tokens := by
  have loss := score_edit_bound N key alignment
  have bounded : (cost : ℚ) ≤ 96 := by exact_mod_cast cost_limit
  linarith

/-- The 4,000-token writer remains detected after any 96 unit edits. The
editor may inspect the entire key; the deterministic edit bound is pointwise.
The failure probability is proved from the writer's actual polynomial law. -/
theorem edited_failure_probability
    (editor : EntropyVector.Words 8 → List Token)
    (budget : ∀ key, ∃ cost ≤ 96, WatermarkEdits.Alignment
      (write (N := 4000) (by decide) key) (editor key) cost) :
    (EntropyVector.seedProgram 8).law.toMeasure.real
      {key | rejects (1/2048) (evaluate 4000 (editor key) key) = false} ≤ 1/8192 := by
  let X := FiniteBernoulli.centeredCount
    (fun position : Fin 4000 => fun key : EntropyVector.Words 8 =>
      marked (PolynomialBlocks.blocks 4000 4 (by decide) key position)) (255/256)
  have measurable_X : Measurable X := FiniteBernoulli.measurable_centeredCount _
    (fun position => measurable_marked.comp (PolynomialBlocks.measurable_block (by decide) position)) _
  have tail := FiniteMomentTail.absolute_probability (EntropyVector.seedProgram 8) X measurable_X
    1 (3107/8) (by norm_num)
  have second : (EntropyVector.seedProgram 8).expect (fun key => X key^2) =
      4000*(255/256)*(1/256) := writer_second_moment (by decide) (by decide) (by decide)
  have tail_bound : (EntropyVector.seedProgram 8).law.toMeasure.real
      {key | (3107/8 : ℝ) ≤ |X key|} ≤ 1/8192 := by
    norm_num only [Nat.mul_one] at tail
    rw [second] at tail
    exact tail.trans (by norm_num)
  apply (measureReal_mono ?_).trans tail_bound
  intro key failed
  obtain ⟨cost, cost_limit, alignment⟩ := budget key
  have length : (editor key).length ≤ 4096 := by
    have bound := alignment.length_le
    rw [write_length] at bound
    omega
  have small : score 4000 key (write (N := 4000) (by decide) key) < 3596 := by
    by_contra large
    have accepted := rejects_of_score 4000 (editor key) key ⟨by decide, by decide, length⟩
      (edited_large (by decide) key (editor key) cost alignment cost_limit (le_of_not_gt large))
    rw [failed] at accepted
    cases accepted
  have score_identity : X key =
      (score 4000 key (write (N := 4000) (by decide) key) : ℝ) - 4000*(255/256) := by
    dsimp only [X]
    rw [FiniteBernoulli.centeredCount_eq, score_write]
    simp only [FiniteBernoulli.count, Rat.cast_sum, FiniteBernoulli.value_cast, Nat.cast_ofNat]
  change (3107/8 : ℝ) ≤ |X key|
  rw [score_identity]
  have small_real : (score 4000 key (write (N := 4000) (by decide) key) : ℝ) < 3596 := by
    exact_mod_cast small
  apply (neg_le_abs _).trans'
  linarith

end Stochastic.WatermarkRobust
