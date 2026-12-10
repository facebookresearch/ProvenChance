-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Polynomial.RefinedCertificate
@[expose] public section
namespace Stochastic.WatermarkMultipleDocuments
open MeasureTheory Numeric
open scoped ENNReal BigOperators

/-- All documents share the identical key. Their detector events may overlap
arbitrarily; cross-document independence is unnecessary for this family bound. -/
theorem familywise {Context : Type*} {D W : Nat} (length : Fin D → Nat)
    (plans : ∀ d : Fin D,WatermarkPolynomial.KeyPlan Context (length d) W)
    (levels : Fin D → ℝ) (lower : ∀ d,0≤levels d) (upper : ∀ d,levels d≤1) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {key | ∃ d : Fin D,IEEE.real ((plans d).refinedNative key)≤levels d}≤
        ∑ d : Fin D,levels d := by
  have union := measureReal_iUnion_fintype_le
    (μ := (EntropyVector.seedProgram W).law.toMeasure)
    (fun d : Fin D => {key | IEEE.real ((plans d).refinedNative key)≤levels d})
  change (EntropyVector.seedProgram W).law.toMeasure.real
    (⋃ d : Fin D,{key | IEEE.real ((plans d).refinedNative key)≤levels d})≤_ at union
  have each (d : Fin D) :
      (EntropyVector.seedProgram W).law.toMeasure.real
        {key | IEEE.real ((plans d).refinedNative key)≤levels d}≤levels d := by
    have h := (plans d).refined_calibrated (levels d) (lower d) (upper d)
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure _ _] at h
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h |>.trans_eq
      (ENNReal.toReal_ofReal (lower d))
  have bounded := union.trans (Finset.sum_le_sum (fun d _ => each d))
  simpa only [Set.iUnion_ofPred] using bounded

end Stochastic.WatermarkMultipleDocuments
