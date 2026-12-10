-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Kernel
public import Stochastic.Watermark.Score.LogPrecision
@[expose] public section

namespace Stochastic.WatermarkBoundedKernel
open MeasureTheory
open scoped ENNReal BigOperators

theorem lower_quantized_le (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (WatermarkBoundedLogScore.lower (UnitUniform.index (2^32) (by decide) u) : ℝ) ≤ ExponentialCDF.quantile u := by
  apply (WatermarkBoundedLogScore.lower_sound _).trans
  apply ExponentialCDF.cdf_strictMono.le_iff_le.mp
  rw [ExponentialCDF.cdf_quantile _ (by exact_mod_cast WatermarkLogScore.uniform_lt_one _),
    ExponentialCDF.cdf_quantile _ hu.2]
  exact WatermarkPValue.quantized_uniform_le u hu

theorem score_coupled (n : Nat) :
    ∀ᵐ tape ∂IntegerGammaSum.uniformSource,
      (score (fun i : Fin (n+1) => WatermarkPValue.quantize tape i.val) : ℝ) ≤ WatermarkPValue.idealScore n tape := by
  have support (i : Nat) : ∀ᵐ tape ∂IntegerGammaSum.uniformSource, tape i ∈ Set.Ico (0 : ℝ) 1 := by
    have h : ∀ᵐ u ∂Probability.uniformUnit.measure, u ∈ Set.Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
    exact (measurePreserving_eval_infinitePi
      (fun _ : Nat => Probability.uniformUnit.measure) i).quasiMeasurePreserving.ae h
  have ha : ∀ᵐ tape ∂IntegerGammaSum.uniformSource, ∀ i : Nat, tape i ∈ Set.Ico (0 : ℝ) 1 :=
    ae_all_iff.mpr support
  filter_upwards [ha] with tape ht
  unfold score WatermarkPValue.idealScore
  push_cast
  exact Finset.sum_le_sum (fun i _ => lower_quantized_le (tape i.val) (ht i.val))

/-- The bounded-denominator rational-log implementation has the same zero-defect
calibration guarantee, for its actual outward-rounded binary64 output. -/
theorem calibrated {n : Nat} (plan : WatermarkPValue.Plan n)
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    WatermarkPValue.wordSource {words | Numeric.IEEE.real (native plan (fun i : Fin (n+1) => words i.val)) ≤ alpha} ≤
      ENNReal.ofReal alpha :=
  WatermarkScoreCalibration.calibrated score (native plan) (score_coupled n)
    (native_conservative plan) alpha h0 h1

noncomputable def idealGridScore {n : Nat} (words : Fin (n+1) → WatermarkScore.Word) : ℝ :=
  ∑ i, ExponentialCDF.quantile (WatermarkLogScore.uniform (words i))

theorem score_error {n : Nat} (words : Fin (n+1) → WatermarkScore.Word) :
    0 ≤ idealGridScore words-(score words : ℝ) ∧
      idealGridScore words-(score words : ℝ) ≤ (n+1 : ℝ)*(WatermarkBoundedLogScore.errorBound : ℝ) := by
  have he : idealGridScore words-(score words : ℝ) =
      ∑ i : Fin (n+1), (ExponentialCDF.quantile (WatermarkLogScore.uniform (words i))-
        (WatermarkBoundedLogScore.lower (words i) : ℝ)) := by
    unfold idealGridScore score
    push_cast
    rw [Finset.sum_sub_distrib]
  rw [he]
  refine ⟨Finset.sum_nonneg (fun i _ => (WatermarkBoundedLogScore.lower_error (words i)).1),?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (WatermarkBoundedLogScore.lower_error (words i)).2)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using h

end Stochastic.WatermarkBoundedKernel
