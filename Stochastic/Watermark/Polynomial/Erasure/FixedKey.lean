-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.Erasure
public import Stochastic.Statistics.ConditionalFalsePositive
@[expose] public section

namespace Stochastic.WatermarkPolynomial.Erasure.FixedKey
open MeasureTheory Numeric
open scoped ENNReal BigOperators

local instance : Finite UInt64 := Finite.of_equiv (Fin UInt64.size) SplitMix.finEquiv.symm

/-- Documents and thresholds are fixed before the shared key is sampled.
Erasures and no-evidence reports use the same executed detector as a release. -/
def events {D : Nat} (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Fin D → List UInt32) (W m : Nat)
    (levels : Fin D → ℝ) : Fin D → Set (EntropyVector.Words W) :=
  fun d => {key | ∃ report output,
    evaluateTokens registry window (texts d) W m key = some report ∧
      report.pvalue = some output ∧ IEEE.real output ≤ levels d}

noncomputable def conditionalRate {D : Nat}
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Fin D → List UInt32) (W m : Nat) (levels : Fin D → ℝ) :
    EntropyVector.Words W → ℝ :=
  ConditionalFalsePositive.rate D (events registry window texts W m levels)

/-- A positive fixed-key statement with explicit quantifiers: except for key
mass at most average(alpha)/threshold, the conditional false-positive rate
over the given finite corpus is below threshold. Independence of documents
is unnecessary; choosing the corpus after learning the key is not covered. -/
theorem bad_key_probability {D : Nat}
    (registry : WatermarkRegistry.Registry WatermarkDetector.Context)
    (window : Nat) (texts : Fin D → List UInt32) (W m : Nat)
    (levels : Fin D → ℝ) (lower : ∀ d, 0 ≤ levels d) (upper : ∀ d, levels d ≤ 1)
    (threshold : ℝ) (positive : 0 < threshold) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {key | threshold ≤ conditionalRate registry window texts W m levels key} ≤
        ((∑ d : Fin D, levels d) / (D : ℝ)) / threshold := by
  have measurable (d : Fin D) :
      MeasurableSet (events registry window texts W m levels d) :=
    (Set.to_countable _).measurableSet
  have base := ConditionalFalsePositive.bad_key_probability (EntropyVector.seedProgram W) D
    (events registry window texts W m levels) measurable threshold positive
  have each (d : Fin D) :
      (EntropyVector.seedProgram W).law.toMeasure.real
        (events registry window texts W m levels d) ≤ levels d := by
    have calibrated := evaluateTokens_calibrated registry window (texts d) W m
      (levels d) (lower d) (upper d)
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure _ _] at calibrated
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr calibrated
      |>.trans_eq (ENNReal.toReal_ofReal (lower d))
  exact base.trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun d _ => each d))
      (Nat.cast_nonneg _)) positive.le)

end Stochastic.WatermarkPolynomial.Erasure.FixedKey
