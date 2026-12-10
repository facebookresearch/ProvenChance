-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Calibration
public import Stochastic.Randomness.BinaryMoments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

namespace Stochastic.WatermarkScoreMean
open MeasureTheory

noncomputable def data (word : Fin BinaryGenerator.cardinal) : ℝ :=
  WatermarkBoundedLogScore.lower word

theorem data_nonnegative (word : Fin BinaryGenerator.cardinal) : 0 ≤ data word := by
  unfold data
  exact_mod_cast WatermarkBoundedLogScore.lower_nonnegative word

theorem data_bounded (word : Fin BinaryGenerator.cardinal) : |data word| ≤ 32 := by
  rw [abs_of_nonneg (data_nonnegative word)]
  unfold data
  exact_mod_cast WatermarkBoundedKernel.lower_le_32 word

theorem quantile_integrable : Integrable ExponentialCDF.quantile Probability.uniformUnit.measure := by
  have hl : IntervalIntegrable Real.log volume (0 : ℝ) 1 := intervalIntegral.intervalIntegrable_log'
  have hs : IntervalIntegrable (fun u : ℝ => Real.log (1-u)) volume 0 1 := by
    simpa only [sub_zero,sub_self] using (hl.comp_sub_left 1).symm
  have hq : IntervalIntegrable ExponentialCDF.quantile volume 0 1 := by
    unfold ExponentialCDF.quantile
    simpa only [Pi.neg_apply] using! hs.neg
  change IntegrableOn ExponentialCDF.quantile (Set.Ico (0 : ℝ) 1) volume
  unfold IntegrableOn
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hq

theorem quantile_mean : (∫ u, ExponentialCDF.quantile u ∂Probability.uniformUnit.measure) = 1 := by
  change (∫ u in Set.Ico (0 : ℝ) 1, ExponentialCDF.quantile u) = 1
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  unfold ExponentialCDF.quantile
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left (fun u : ℝ => Real.log u) 1]
  norm_num [integral_log]

/-- The finite-grid, downward-rounded logarithm score has mean at most one.
This is derived from its actual quantization coupling and an exact integral. -/
theorem mean_le_one : BinaryMoments.wordProgram.expect data ≤ 1 := by
  have law : Probability.uniformUnit.measure.map (UnitUniform.index (2^32) (by decide)) =
      BinaryMoments.wordProgram.law.toMeasure := by
    rw [BinaryMoments.wordProgram,Program.law_uniform]
    exact UnitUniform.index_law _ _
  rw [Program.expect_eq_integral,← law,integral_map (UnitUniform.measurable_index _ _).aemeasurable
    (Measurable.of_discrete (f := data)).aestronglyMeasurable]
  have hi : Integrable (fun u => data (UnitUniform.index (2^32) (by decide) u)) Probability.uniformUnit.measure := by
    apply (integrable_const (32 : ℝ)).mono'
      ((Measurable.of_discrete (f := data)).comp (UnitUniform.measurable_index _ _)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun u => by simpa only [Real.norm_eq_abs,Function.comp_def] using! data_bounded _)
  have support : ∀ᵐ u ∂Probability.uniformUnit.measure, u ∈ Set.Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  have bound : ∀ᵐ u ∂Probability.uniformUnit.measure,
      data (UnitUniform.index (2^32) (by decide) u) ≤ ExponentialCDF.quantile u := by
    filter_upwards [support] with u hu
    exact WatermarkBoundedKernel.lower_quantized_le u hu
  exact (integral_mono_ae hi quantile_integrable bound).trans_eq quantile_mean

end Stochastic.WatermarkScoreMean
