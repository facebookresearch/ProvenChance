-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Score.Bisection
public import Stochastic.Watermark.Numeric.UnitFloatUp
public import Stochastic.Watermark.Gamma.Calibration
@[expose] public section

namespace Stochastic.WatermarkPValue
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open Numeric

structure Plan (n : Nat) where
  count_limit : n+1 ≤ 4096

def score {n : Nat} (words : Fin (n+1) → WatermarkScore.Word) : ℚ :=
  ∑ i, WatermarkScore.lower (words i)

theorem score_nonnegative {n : Nat} (words : Fin (n+1) → WatermarkScore.Word) : 0 ≤ score words :=
  Finset.sum_nonneg (fun i _ => (WatermarkScore.lower_sound (words i)).1)

theorem score_bounded {n : Nat} (plan : Plan n) (words : Fin (n+1) → WatermarkScore.Word) :
    score words ≤ 2^18 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (f := fun i : Fin (n+1) => WatermarkScore.lower (words i))
    (g := fun _ : Fin (n+1) => (32 : ℚ)) (fun i _ => (WatermarkScore.lower_sound (words i)).2.1)
  have hn : (n+1 : ℚ) ≤ 4096 := by exact_mod_cast plan.count_limit
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold score
  norm_num only [show (2 : ℚ)^18 = 262144 by norm_num]
  have hcast : ((n+1 : Nat) : ℚ) = (n+1 : ℚ) := by push_cast; rfl
  rw [hcast] at h
  linarith

/-- Precision scales with the actual score. Fixed precision would underflow
large Gamma tails before multiplying by the polynomial. -/
def precision (x : ℚ) : Nat := 2*Nat.ceil x+512

def rational {n : Nat} (_plan : Plan n) (words : Fin (n+1) → WatermarkScore.Word) : ℚ :=
  let x := score words
  IntegerGammaBounds.upperTail n x 18 (precision x)

def input {n : Nat} (plan : Plan n) (words : Fin (n+1) → WatermarkScore.Word) : UnitFloatUp.Input :=
  ⟨rational plan words,IntegerGammaBounds.upperTail_nonnegative _ _ _ _ (score_nonnegative words),
    IntegerGammaBounds.upperTail_le_one _ _ _ _⟩

def native {n : Nat} (plan : Plan n) (words : Fin (n+1) → WatermarkScore.Word) : Float :=
  UnitFloatUp.native (input plan words)

theorem native_finite {n : Nat} (plan : Plan n) (words : Fin (n+1) → WatermarkScore.Word) :
    (native plan words).isFinite = true := UnitFloatUp.finite _

theorem native_conservative {n : Nat} (plan : Plan n) (words : Fin (n+1) → WatermarkScore.Word) :
    IntegerGammaCalibration.tail n (score words) ≤ IEEE.real (native plan words) := by
  exact (IntegerGammaBounds.upperTail_sound n (score words) 18 (precision (score words))
    (score_nonnegative words) (score_bounded plan words)).trans
    (UnitFloatUp.real_conservative (input plan words))

noncomputable def wordMeasure : Measure WatermarkScore.Word :=
  (uniformLaw (2^32) (by decide)).toMeasure
instance wordProbability : IsProbabilityMeasure wordMeasure := by
  unfold wordMeasure
  infer_instance

noncomputable def wordSource : Measure (Nat → WatermarkScore.Word) :=
  Measure.infinitePi (fun _ : Nat => wordMeasure)
instance sourceProbability : IsProbabilityMeasure wordSource := by
  unfold wordSource
  infer_instance

noncomputable def quantize (tape : Nat → ℝ) (i : Nat) : WatermarkScore.Word :=
  UnitUniform.index (2^32) (by decide) (tape i)

@[fun_prop] theorem measurable_quantize : Measurable quantize := by
  unfold quantize
  fun_prop

theorem quantize_law : IntegerGammaSum.uniformSource.map quantize = wordSource := by
  unfold IntegerGammaSum.uniformSource quantize
  rw [Measure.infinitePi_map_pi _
    (fun _ => UnitUniform.measurable_index (2^32) (by decide))]
  simp_rw [UnitUniform.index_law]
  rfl

theorem quantized_uniform_le (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (WatermarkScore.uniform (UnitUniform.index (2^32) (by decide) u) : ℝ) ≤ u := by
  have hf := Nat.floor_le (mul_nonneg (show (0 : ℝ) ≤ (2^32 : Nat) by positivity) hu.1)
  have hi := UnitUniform.floor_lt (2^32) (by decide) u hu
  simp only [WatermarkScore.uniform,UnitUniform.index,Nat.mod_eq_of_lt hi,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  apply (div_le_iff₀ (show (0 : ℝ) < 2^32 by positivity)).mpr
  simpa only [Nat.cast_pow,Nat.cast_ofNat,mul_comm] using hf

theorem lower_quantized_le (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (WatermarkScore.lower (UnitUniform.index (2^32) (by decide) u) : ℝ) ≤
      ExponentialCDF.quantile u := by
  apply (WatermarkScore.lower_sound _).2.2.trans
  apply ExponentialCDF.cdf_strictMono.le_iff_le.mp
  rw [ExponentialCDF.cdf_quantile _ (by exact_mod_cast WatermarkScore.uniform_lt_one _),
    ExponentialCDF.cdf_quantile _ hu.2]
  exact quantized_uniform_le u hu

noncomputable def idealScore (n : Nat) (tape : Nat → ℝ) : ℝ :=
  ∑ i : Fin (n+1), ExponentialCDF.quantile (tape i.val)

@[fun_prop] theorem measurable_idealScore (n : Nat) : Measurable (idealScore n) := by
  unfold idealScore
  fun_prop

theorem score_coupled (n : Nat) :
    ∀ᵐ tape ∂IntegerGammaSum.uniformSource,
      (score (fun i : Fin (n+1) => quantize tape i.val) : ℝ) ≤ idealScore n tape := by
  have support (i : Nat) : ∀ᵐ tape ∂IntegerGammaSum.uniformSource, tape i ∈ Set.Ico (0 : ℝ) 1 := by
    have h : ∀ᵐ u ∂Probability.uniformUnit.measure, u ∈ Set.Ico (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ico
    exact (measurePreserving_eval_infinitePi
      (fun _ : Nat => Probability.uniformUnit.measure) i).quasiMeasurePreserving.ae h
  have ha : ∀ᵐ tape ∂IntegerGammaSum.uniformSource, ∀ i : Nat, tape i ∈ Set.Ico (0 : ℝ) 1 :=
    ae_all_iff.mpr support
  filter_upwards [ha] with tape ht
  unfold score idealScore
  push_cast
  exact Finset.sum_le_sum (fun i _ => lower_quantized_le (tape i.val) (ht i.val))

/-- The executed binary64 p-value is super-uniform with zero additive grid or
numerical defect. Its conservative inequalities are part of the proof. -/
theorem conservative_calibrated {n : Nat}
    (output : (Fin (n+1) → WatermarkScore.Word) → Float)
    (hconservative : ∀ words, IntegerGammaCalibration.tail n (score words) ≤ Numeric.IEEE.real (output words))
    (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    wordSource {words | IEEE.real (output (fun i : Fin (n+1) => words i.val)) ≤ alpha} ≤
      ENNReal.ofReal alpha := by
  let event : Set (Nat → WatermarkScore.Word) :=
    {words | IEEE.real (output (fun i : Fin (n+1) => words i.val)) ≤ alpha}
  have hm : MeasurableSet event := by
    have hp : Measurable (output) := Measurable.of_discrete
    have hr : Measurable IEEE.real := Measurable.of_discrete
    exact measurableSet_le (hr.comp (hp.comp (by fun_prop))) measurable_const
  rw [← quantize_law,Measure.map_apply measurable_quantize hm]
  have he : IntegerGammaSum.uniformSource {tape | IntegerGammaCalibration.tail n (idealScore n tape) ≤ alpha} =
      ENNReal.ofReal alpha := by
    have hlaw : IntegerGammaSum.uniformSource.map (idealScore n) = IntegerGammaCalibration.measure n :=
      IntegerGammaSum.uniform_score_sum_law n
    rw [← IntegerGammaCalibration.tail_calibrated n alpha h0 h1,← hlaw]
    rw [Measure.map_apply (measurable_idealScore n)
      (measurableSet_le (IntegerGammaCalibration.measurable_tail n) measurable_const)]
    rfl
  apply le_trans (measure_mono_ae ?_) he.le
  filter_upwards [score_coupled n] with tape hscore
  intro ht
  change IEEE.real (output (fun i : Fin (n+1) => quantize tape i.val)) ≤ alpha at ht
  have monotone : IntegerGammaCalibration.tail n (idealScore n tape) ≤
      IntegerGammaCalibration.tail n (score (fun i : Fin (n+1) => quantize tape i.val)) :=
    measureReal_mono (fun _ h => hscore.trans_lt h)
  exact monotone.trans ((hconservative _).trans ht)


theorem calibrated {n : Nat} (plan : Plan n) (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    wordSource {words | IEEE.real (native plan (fun i : Fin (n+1) => words i.val)) ≤ alpha} ≤
      ENNReal.ofReal alpha :=
  conservative_calibrated (native plan) (native_conservative plan) alpha h0 h1

end Stochastic.WatermarkPValue
