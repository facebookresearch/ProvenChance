-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.ConditionalFalsePositive
public import Stochastic.Watermark.Polynomial.RefinedCertificate
@[expose] public section
namespace Stochastic.WatermarkDocumentRate
open MeasureTheory Numeric
open scoped ENNReal BigOperators

local instance : Finite UInt64 := Finite.of_equiv (Fin UInt64.size) SplitMix.finEquiv.symm

def events {Context : Type*} {D W : Nat} (length : Fin D → Nat)
    (plans : ∀ d : Fin D,WatermarkPolynomial.KeyPlan Context (length d) W)
    (levels : Fin D → ℝ) : Fin D → Set (EntropyVector.Words W) :=
  fun d => {key | IEEE.real ((plans d).refinedNative key)≤levels d}

noncomputable def conditionalRate {Context : Type*} {D W : Nat} (length : Fin D → Nat)
    (plans : ∀ d : Fin D,WatermarkPolynomial.KeyPlan Context (length d) W)
    (levels : Fin D → ℝ) : EntropyVector.Words W → ℝ :=
  ConditionalFalsePositive.rate D (events length plans levels)

theorem key_probability {Context : Type*} {D W : Nat} (length : Fin D → Nat)
    (plans : ∀ d : Fin D,WatermarkPolynomial.KeyPlan Context (length d) W)
    (levels : Fin D → ℝ) (lower : ∀ d,0≤levels d) (upper : ∀ d,levels d≤1)
    (threshold : ℝ) (positive : 0<threshold) :
    (EntropyVector.seedProgram W).law.toMeasure.real
      {key | threshold≤conditionalRate length plans levels key}≤
        ((∑ d : Fin D,levels d)/(D : ℝ))/threshold := by
  have measurable (d : Fin D) : MeasurableSet (events length plans levels d) :=
    (Set.to_countable _).measurableSet
  have h := ConditionalFalsePositive.bad_key_probability (EntropyVector.seedProgram W) D
    (events length plans levels) measurable threshold positive
  have each (d : Fin D) :
      (EntropyVector.seedProgram W).law.toMeasure.real (events length plans levels d)≤levels d := by
    have hd := (plans d).refined_calibrated (levels d) (lower d) (upper d)
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure _ _] at hd
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hd |>.trans_eq
      (ENNReal.toReal_ofReal (lower d))
  exact h.trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun d _ => each d)) (Nat.cast_nonneg _)) positive.le)

end Stochastic.WatermarkDocumentRate
