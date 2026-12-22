-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.Erasure.Anytime
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
@[expose] public section

namespace Stochastic.WatermarkPolynomial.Erasure.Anytime
open MeasureTheory Numeric
open scoped ENNReal

local instance : Finite UInt64 := Finite.of_equiv (Fin UInt64.size) SplitMix.finEquiv.symm

/-- Each rejection deposits the exact rational value 1/alpha. The spending
levels sum to alpha, so the total expected deposits are at most one even when
all scores depend on the same key. This process starts with zero capital. -/
noncomputable def contribution
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat) (alpha : ℚ)
    (i : Nat) (key : EntropyVector.Words W) : ℝ≥0∞ :=
  if rejects (level alpha i) (evaluateTokens registry window (texts i) W m key) then
    ENNReal.ofReal ((1 / alpha : ℚ) : ℝ) else 0

noncomputable def totalCapital
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat) (alpha : ℚ)
    (key : EntropyVector.Words W) : ℝ≥0∞ :=
  ∑' i, contribution registry window texts W m alpha i key

theorem contribution_measurable
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat) (alpha : ℚ) (i : Nat) :
    Measurable (contribution registry window texts W m alpha i) := by
  let event : Set (EntropyVector.Words W) := {key |
    rejects (level alpha i) (evaluateTokens registry window (texts i) W m key) = true}
  have equality : contribution registry window texts W m alpha i =
      event.indicator (fun _ => ENNReal.ofReal ((1 / alpha : ℚ) : ℝ)) := by
    funext key
    by_cases rejected : rejects (level alpha i)
      (evaluateTokens registry window (texts i) W m key) = true
    · simp [contribution, event, rejected]
    · simp [contribution, event, rejected]
  rw [equality]
  exact measurable_const.indicator (Set.to_countable _).measurableSet

theorem contribution_expectation
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat)
    (alpha : ℚ) (nonnegative : 0 ≤ alpha) (upper : alpha ≤ 1) (i : Nat) :
    (∫⁻ key, contribution registry window texts W m alpha i key
      ∂(EntropyVector.seedProgram W).law.toMeasure) ≤
        ENNReal.ofReal ((1 / alpha : ℚ) : ℝ) * ENNReal.ofReal (level alpha i : ℝ) := by
  let event : Set (EntropyVector.Words W) := {key |
    rejects (level alpha i) (evaluateTokens registry window (texts i) W m key) = true}
  have equality : contribution registry window texts W m alpha i =
      event.indicator (fun _ => ENNReal.ofReal ((1 / alpha : ℚ) : ℝ)) := by
    funext key
    by_cases rejected : rejects (level alpha i)
      (evaluateTokens registry window (texts i) W m key) = true
    · simp [contribution, event, rejected]
    · simp [contribution, event, rejected]
  rw [equality, lintegral_indicator_const (Set.to_countable _).measurableSet]
  have subset : event ⊆ {key | ∃ report output,
      evaluateTokens registry window (texts i) W m key = some report ∧
        report.pvalue = some output ∧ IEEE.real output ≤ (level alpha i : ℝ)} :=
    fun _ rejected => rejects_sound _ _ rejected
  have probability := (measure_mono subset).trans (evaluateTokens_calibrated registry window (texts i) W m _
    (by exact_mod_cast level_nonnegative alpha nonnegative i)
    (by exact_mod_cast (level_le alpha nonnegative i).trans upper))
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure] at probability
  simpa only [mul_comm] using mul_le_mul_left probability (ENNReal.ofReal ((1 / alpha : ℚ) : ℝ))

theorem totalCapital_expectation
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat)
    (alpha : ℚ) (positive : 0 < alpha) (upper : alpha ≤ 1) :
    (∫⁻ key, totalCapital registry window texts W m alpha key
      ∂(EntropyVector.seedProgram W).law.toMeasure) ≤ 1 := by
  simp only [totalCapital]
  rw [lintegral_tsum
    (fun i => (contribution_measurable registry window texts W m alpha i).aemeasurable)]
  calc
    _ ≤ ∑' i, ENNReal.ofReal ((1 / alpha : ℚ) : ℝ) * ENNReal.ofReal (level alpha i : ℝ) :=
      tsum_le_tsum (contribution_expectation registry window texts W m alpha positive.le upper)
    _ = ENNReal.ofReal ((1 / alpha : ℚ) : ℝ) * ENNReal.ofReal (alpha : ℝ) := by
      rw [ENNReal.tsum_mul_left, sum_levels alpha positive.le]
    _ = 1 := by
      rw [← ENNReal.ofReal_mul (by exact_mod_cast one_div_nonneg.mpr positive.le),
        ← Rat.cast_mul, one_div_mul_cancel positive.ne', Rat.cast_one, ENNReal.ofReal_one]

theorem scan_capital_nonnegative
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat)
    (alpha : ℚ) (nonnegative : 0 ≤ alpha) (key : EntropyVector.Words W) (n : Nat) :
    0 ≤ (scan registry window texts W m alpha key n).capital := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have fields := scan_fields registry window texts W m alpha key n
    simp only [scan, State.step, fields.1, fields.2.1, fields.2.2]
    apply add_nonneg ih
    split
    · exact one_div_nonneg.mpr nonnegative
    · exact le_rfl

/-- The machine's rational accumulator is exactly the partial e-value sum.
This correspondence does not use a rounded floating-point capital value. -/
theorem scan_capital_eq
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat)
    (alpha : ℚ) (nonnegative : 0 ≤ alpha) (key : EntropyVector.Words W) (n : Nat) :
    ENNReal.ofReal ((scan registry window texts W m alpha key n).capital : ℝ) =
      ∑ i ∈ Finset.range n, contribution registry window texts W m alpha i key := by
  induction n with
  | zero => simp [scan, initial]
  | succ n ih =>
    have fields := scan_fields registry window texts W m alpha key n
    have previous := scan_capital_nonnegative registry window texts W m alpha nonnegative key n
    simp only [scan, State.step, fields.1, fields.2.1, fields.2.2, Finset.sum_range_succ]
    rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast previous), ih]
    · congr 1
      unfold contribution
      split <;> simp
    · split
      · exact_mod_cast one_div_nonneg.mpr nonnegative
      · norm_num

/-- Every key-dependent finite stopping index gives a stopped e-value with
expectation at most one. The result is stronger than restricting to stopping
times of the report filtration, because the partial sums are nonnegative and
dominated by one integrable total sum. Texts remain fixed before key sampling. -/
theorem stopped_capital_expectation
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat)
    (alpha : ℚ) (positive : 0 < alpha) (upper : alpha ≤ 1)
    (stop : EntropyVector.Words W → Nat) :
    (∫⁻ key, ENNReal.ofReal
      ((scan registry window texts W m alpha key (stop key)).capital : ℝ)
      ∂(EntropyVector.seedProgram W).law.toMeasure) ≤ 1 := by
  apply (lintegral_mono _).trans (totalCapital_expectation registry window texts W m alpha positive upper)
  intro key
  change ENNReal.ofReal ((scan registry window texts W m alpha key (stop key)).capital : ℝ) ≤ _
  rw [scan_capital_eq registry window texts W m alpha positive.le key (stop key)]
  exact sum_le_tsum _

/-- Simultaneous rejection at any capital threshold. In particular, a
threshold 1/beta yields an all-time false-positive bound beta. -/
theorem ever_capital
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Nat → List UInt32) (W m : Nat)
    (alpha : ℚ) (positive : 0 < alpha) (upper : alpha ≤ 1)
    (threshold : ℚ) (threshold_positive : 0 < threshold) :
    (EntropyVector.seedProgram W).law.toOuterMeasure
      {key | ∃ n, threshold ≤ (scan registry window texts W m alpha key n).capital} ≤
        ENNReal.ofReal ((1 / threshold : ℚ) : ℝ) := by
  have threshold_real : (0 : ℝ) < threshold := by exact_mod_cast threshold_positive
  have subset : {key | ∃ n, threshold ≤ (scan registry window texts W m alpha key n).capital} ⊆
      {key | ENNReal.ofReal (threshold : ℝ) ≤ totalCapital registry window texts W m alpha key} := by
    rintro key ⟨n, crossed⟩
    have cast : ENNReal.ofReal (threshold : ℝ) ≤
        ENNReal.ofReal ((scan registry window texts W m alpha key n).capital : ℝ) :=
      ENNReal.ofReal_le_ofReal (by exact_mod_cast crossed)
    rw [scan_capital_eq registry window texts W m alpha positive.le key n] at cast
    exact cast.trans (sum_le_tsum _)
  have measurable : Measurable (totalCapital registry window texts W m alpha) := measurable_of_countable _
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure]
  calc
    _ ≤ (EntropyVector.seedProgram W).law.toMeasure
        {key | ENNReal.ofReal (threshold : ℝ) ≤ totalCapital registry window texts W m alpha key} :=
      measure_mono subset
    _ ≤ (∫⁻ key, totalCapital registry window texts W m alpha key
        ∂(EntropyVector.seedProgram W).law.toMeasure) / ENNReal.ofReal (threshold : ℝ) :=
      meas_ge_le_lintegral_div measurable.aemeasurable
        (ENNReal.ofReal_pos.mpr threshold_real).ne' ENNReal.ofReal_ne_top
    _ ≤ 1 / ENNReal.ofReal (threshold : ℝ) :=
      ENNReal.div_le_div_right (totalCapital_expectation registry window texts W m alpha positive upper) _
    _ = _ := by
      rw [Rat.cast_div, Rat.cast_one, ENNReal.ofReal_div_of_pos threshold_real, ENNReal.ofReal_one]

end Stochastic.WatermarkPolynomial.Erasure.Anytime
