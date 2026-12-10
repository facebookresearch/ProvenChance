-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.MultipleDocuments.Basic
@[expose] public section
namespace Stochastic.WatermarkMultipleDocuments
open MeasureTheory Numeric
open scoped ENNReal BigOperators

/-- The complete joint key-source defect is charged once for the whole
family of documents, rather than once per document. -/
theorem actual_source {Context : Type*} {D W : Nat} (length : Fin D → Nat)
    (plans : ∀ d : Fin D,WatermarkPolynomial.KeyPlan Context (length d) W)
    (levels : Fin D → ℝ) (lower : ∀ d,0≤levels d) (upper : ∀ d,levels d≤1)
    (actual : PMF (EntropyVector.Words W)) (scale slack : ENNReal)
    (source : LawApproximation actual (EntropyVector.seedProgram W).law scale slack) :
    actual.toOuterMeasure {key | ∃ d : Fin D,IEEE.real ((plans d).refinedNative key)≤levels d}≤
      min 1 (scale*ENNReal.ofReal (∑ d : Fin D,levels d)+slack) := by
  apply source.transfer
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure _ _]
  have h := familywise length plans levels lower upper
  have bound_nonnegative : 0≤∑ d : Fin D,levels d := Finset.sum_nonneg (fun d _ => lower d)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal bound_nonnegative,measureReal_def] using h

end Stochastic.WatermarkMultipleDocuments
