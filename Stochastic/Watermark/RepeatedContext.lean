-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Detector
public import Stochastic.Watermark.Gamma.TailCap64
@[expose] public section
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace Stochastic.WatermarkRepeatedContext
open MeasureTheory Numeric
open scoped ENNReal BigOperators

/-- The actual cached logarithm enclosure gives a strict concrete lower endpoint. -/
theorem log_two_lower : (11/16 : ℚ) ≤ WatermarkLogScore.logTwo.lo := by
  with_unfolding_all decide

theorem log_two_real : (11/16 : ℝ) ≤ Real.log 2 := by
  have h := (FloatLib.Numerics.Enclosure.contains_logSeries 2 63 (by norm_num)).1
  have hc := Rat.cast_le (K := ℝ).mpr log_two_lower
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hc
  exact hc.trans h

theorem quantile_seven_eighths : ExponentialCDF.quantile (7/8 : ℝ) = 3*Real.log 2 := by
  unfold ExponentialCDF.quantile
  have he : (1-(7/8 : ℝ)) = ((2 : ℝ)^3)⁻¹ := by norm_num
  rw [he,Real.log_inv,Real.log_pow]
  ring

theorem bounded_error_small : WatermarkBoundedLogScore.errorBound ≤ (1/16 : ℚ) := by
  with_unfolding_all decide

theorem bounded_lower_at_least_two (word : WatermarkScore.Word)
    (hu : (7/8 : ℚ) ≤ WatermarkLogScore.uniform word) :
    (2 : ℚ) ≤ WatermarkBoundedLogScore.lower word := by
  have hur : (7/8 : ℝ) ≤ (WatermarkLogScore.uniform word : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hu
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h
  have hm : ExponentialCDF.quantile (7/8 : ℝ) ≤
      ExponentialCDF.quantile (WatermarkLogScore.uniform word) := by
    apply ExponentialCDF.cdf_strictMono.le_iff_le.mp
    rw [ExponentialCDF.cdf_quantile _ (by norm_num),ExponentialCDF.cdf_quantile _
      (by exact_mod_cast WatermarkLogScore.uniform_lt_one word)]
    exact hur
  rw [quantile_seven_eighths] at hm
  have he := (WatermarkBoundedLogScore.lower_error word).2
  have hb : (WatermarkBoundedLogScore.errorBound : ℝ) ≤ (1/16 : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr bounded_error_small
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h
  have hs : (2 : ℝ) ≤ (WatermarkBoundedLogScore.lower word : ℝ) := by
    linarith [log_two_real]
  exact_mod_cast hs

theorem bounded_native_cap (words : Fin 64 → WatermarkScore.Word)
    (hs : (128 : ℚ) ≤ WatermarkBoundedKernel.score words) :
    IEEE.observed (WatermarkBoundedKernel.native (n := 63) ⟨by decide⟩ words) ≤ (1/2^20 : ℚ) := by
  have hq : WatermarkBoundedKernel.rational (n := 63) ⟨by decide⟩ words ≤ (1/2^20 : ℚ) := by
    unfold WatermarkBoundedKernel.rational
    dsimp only
    have ht : WatermarkThreshold.threshold 63 ≤ WatermarkBoundedKernel.score words := by
      have he : WatermarkThreshold.threshold 63 = (128 : ℚ) := by norm_num [WatermarkThreshold.threshold]
      rw [he]
      exact hs
    rw [ite_eq_left ht]
    exact (min_le_right _ _).trans gamma64_cap
  rw [← probabilityCapValue] at hq ⊢
  exact UnitFloatUp.bounded (WatermarkBoundedKernel.input (n := 63) ⟨by decide⟩ words) probabilityCapCode hq

def rawRepeated (word : WatermarkScore.Word) : Float :=
  WatermarkBoundedKernel.native (n := 63) ⟨by decide⟩ (fun _ => word)

theorem rawRepeated_small (word : WatermarkScore.Word)
    (hu : (7/8 : ℚ) ≤ WatermarkLogScore.uniform word) :
    IEEE.real (rawRepeated word) ≤ (1/2^20 : ℝ) := by
  have hl := bounded_lower_at_least_two word hu
  have hs : (128 : ℚ) ≤ WatermarkBoundedKernel.score (n := 63) (fun _ => word) := by
    simp only [WatermarkBoundedKernel.score,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    linarith
  have h := bounded_native_cap (fun _ => word) hs
  have hr := Rat.cast_le (K := ℝ).mpr h
  simpa only [IEEE.observed_cast,rawRepeated,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using! hr

/-- The upper eighth of the actual finite word law has exactly probability 1/8. -/
theorem upper_eighth_mass :
    WatermarkPValue.wordMeasure {word | 7*2^29 ≤ word.val} = ENNReal.ofReal (1/8 : ℝ) := by
  have hm : MeasurableSet {word : WatermarkScore.Word | 7*2^29 ≤ word.val} := MeasurableSet.of_discrete
  have he : (UnitUniform.index (2^32) (by decide) ⁻¹' {word | 7*2^29 ≤ word.val}) ∩
      Set.Ico (0 : ℝ) 1 = Set.Ico (7/8 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨hx,hs⟩
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,UnitUniform.index,
        Nat.cast_pow,Nat.cast_ofNat] at hx
      have hf := UnitUniform.floor_lt (2^32) (by decide) x hs
      simp only [Nat.cast_pow,Nat.cast_ofNat] at hf
      rw [Nat.mod_eq_of_lt hf,
        Nat.le_floor_iff (mul_nonneg (by norm_num) hs.1)] at hx
      refine ⟨?_,hs.2⟩
      norm_num at hx
      linarith
    · intro hx
      have hs : x ∈ Set.Ico (0 : ℝ) 1 := ⟨(by linarith [hx.1]),hx.2⟩
      refine ⟨?_,hs⟩
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,UnitUniform.index,
        Nat.cast_pow,Nat.cast_ofNat]
      have hf := UnitUniform.floor_lt (2^32) (by decide) x hs
      simp only [Nat.cast_pow,Nat.cast_ofNat] at hf
      rw [Nat.mod_eq_of_lt hf,
        Nat.le_floor_iff (mul_nonneg (by norm_num) hs.1)]
      norm_num
      linarith [hx.1]
  rw [WatermarkPValue.wordMeasure,← UnitUniform.index_law (2^32) (by decide),
    Measure.map_apply (UnitUniform.measurable_index _ _) hm,Probability.uniformUnit,
    Measure.restrict_apply (hm.preimage (UnitUniform.measurable_index _ _)),he,Real.volume_Ico]
  norm_num

theorem word_upper_uniform (word : WatermarkScore.Word) (h : 7*2^29 ≤ word.val) :
    (7/8 : ℚ) ≤ WatermarkLogScore.uniform word := by
  unfold WatermarkLogScore.uniform
  apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 2^32)).mpr
  have hc : (7*2^29 : ℚ) ≤ word.val := by exact_mod_cast h
  norm_num at hc ⊢
  exact hc

/-- An executed 64-copy detector without deduplication has false-positive mass
at least 1/8 at threshold 2^-20. This contradicts its nominal calibration. -/
theorem repeated_context_inflation :
    ENNReal.ofReal (1/8 : ℝ) ≤ WatermarkPValue.wordMeasure
      {word | IEEE.real (rawRepeated word) ≤ (1/2^20 : ℝ)} := by
  rw [← upper_eighth_mass]
  apply measure_mono
  intro word h
  exact rawRepeated_small word (word_upper_uniform word h)

theorem repeated_context_not_calibrated :
    ¬ WatermarkPValue.wordMeasure {word | IEEE.real (rawRepeated word) ≤ (1/2^20 : ℝ)} ≤
      ENNReal.ofReal (1/2^20 : ℝ) := by
  intro h
  have hc := repeated_context_inflation.trans h
  norm_num at hc

end Stochastic.WatermarkRepeatedContext
