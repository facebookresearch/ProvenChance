-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.Score
public import Stochastic.Sampling.Gumbel.MidpointScoreCDF
public import Stochastic.Analysis.CDFTransport.Approximate
@[expose] public section
namespace Stochastic.GumbelMidpoint
open Set MeasureTheory

noncomputable def codeMeasure : Measure Code :=
  (uniformLaw (2^32) (Nat.two_pow_pos 32)).toMeasure

instance code_probability : IsProbabilityMeasure codeMeasure := by
  unfold codeMeasure
  infer_instance

noncomputable def floatScoreLaw (value : Float) : Measure ℝ :=
  codeMeasure.map (fun code => Numeric.IEEE.real (score value code))

instance float_score_probability (value : Float) : IsProbabilityMeasure (floatScoreLaw value) := by
  unfold floatScoreLaw
  infer_instance

theorem reference_closed (value : Float) (t : ℝ) :
    |(codeMeasure.map (fun code => Numeric.IEEE.real value+idealNoise code)).real (Iic t)-
      (GumbelIdeal.score (Numeric.IEEE.real value)).real (Iic t)|≤(1 : ℝ)/2^33 := by
  have event : (codeMeasure.map (fun code => Numeric.IEEE.real value+idealNoise code)).real (Iic t)=
      (program.law.toMeasure.map Numeric.IEEE.real).real
        (Iic (Real.exp (-Real.exp (Numeric.IEEE.real value-t)))) := by
    rw [map_measureReal_apply (Measurable.of_discrete) measurableSet_Iic,
      map_measureReal_apply (Measurable.of_discrete) measurableSet_Iic]
    unfold Measure.real
    rw [program,Program.law_map,Program.law_uniform,
      PMF.toMeasure_map_apply point _ _ (Measurable.of_discrete)
        ((Measurable.of_discrete : Measurable Numeric.IEEE.real) measurableSet_Iic)]
    apply congrArg ENNReal.toReal
    apply congrArg ((uniformLaw (2^32) (Nat.two_pow_pos 32)).toMeasure)
    ext code
    change Numeric.IEEE.real value+idealNoise code≤t ↔
      Numeric.IEEE.real (point code)≤Real.exp (-Real.exp (Numeric.IEEE.real value-t))
    rw [idealNoise,← sub_eq_add_neg]
    exact GumbelIdeal.threshold_closed _ _ _ (point_positive code) (point_less_one code)
  rw [event,GumbelIdeal.closed_cdf]
  have bound := closed_cdf (Real.exp (-Real.exp (Numeric.IEEE.real value-t)))
  rw [GumbelIdeal.uniform_closed _ (GumbelIdeal.cdf_inside _ _)] at bound
  exact bound

theorem reference_open (value : Float) (t : ℝ) :
    |(codeMeasure.map (fun code => Numeric.IEEE.real value+idealNoise code)).real (Iio t)-
      (GumbelIdeal.score (Numeric.IEEE.real value)).real (Iio t)|≤(1 : ℝ)/2^33 := by
  have event : (codeMeasure.map (fun code => Numeric.IEEE.real value+idealNoise code)).real (Iio t)=
      (program.law.toMeasure.map Numeric.IEEE.real).real
        (Iio (Real.exp (-Real.exp (Numeric.IEEE.real value-t)))) := by
    rw [map_measureReal_apply (Measurable.of_discrete) measurableSet_Iio,
      map_measureReal_apply (Measurable.of_discrete) measurableSet_Iio]
    unfold Measure.real
    rw [program,Program.law_map,Program.law_uniform,
      PMF.toMeasure_map_apply point _ _ (Measurable.of_discrete)
        ((Measurable.of_discrete : Measurable Numeric.IEEE.real) measurableSet_Iio)]
    apply congrArg ENNReal.toReal
    apply congrArg ((uniformLaw (2^32) (Nat.two_pow_pos 32)).toMeasure)
    ext code
    change Numeric.IEEE.real value+idealNoise code<t ↔
      Numeric.IEEE.real (point code)<Real.exp (-Real.exp (Numeric.IEEE.real value-t))
    rw [idealNoise,← sub_eq_add_neg]
    exact GumbelIdeal.threshold_open _ _ _ (point_positive code) (point_less_one code)
  rw [event,GumbelIdeal.open_cdf]
  have bound := open_cdf (Real.exp (-Real.exp (Numeric.IEEE.real value-t)))
  rw [GumbelIdeal.uniform_open _ (GumbelIdeal.cdf_inside _ _)] at bound
  exact bound

theorem scoreError_nonnegative (value : Float) : 0≤(scoreError value : ℝ) := by
  rw [score_error_real]
  positivity

theorem ideal_closed_increments (value : Float) (t : ℝ) :
    (GumbelIdeal.score (Numeric.IEEE.real value)).real (Iic (t+(scoreError value : ℝ)))-
      (GumbelIdeal.score (Numeric.IEEE.real value)).real (Iic t)≤(scoreError value : ℝ) ∧
    (GumbelIdeal.score (Numeric.IEEE.real value)).real (Iic t)-
      (GumbelIdeal.score (Numeric.IEEE.real value)).real (Iic (t-(scoreError value : ℝ)))≤(scoreError value : ℝ) := by
  simp only [GumbelIdeal.closed_cdf]
  constructor
  · have h := GumbelIdeal.cdf_difference (Numeric.IEEE.real value) (t+(scoreError value : ℝ)) t
    rw [add_sub_cancel_left,abs_of_nonneg (scoreError_nonnegative value)] at h
    exact (le_abs_self _).trans h
  · have h := GumbelIdeal.cdf_difference (Numeric.IEEE.real value) t (t-(scoreError value : ℝ))
    rw [sub_sub_cancel,abs_of_nonneg (scoreError_nonnegative value)] at h
    exact (le_abs_self _).trans h

theorem ideal_open_increments (value : Float) (t : ℝ) :
    (GumbelIdeal.score (Numeric.IEEE.real value)).real (Iio (t+(scoreError value : ℝ)))-
      (GumbelIdeal.score (Numeric.IEEE.real value)).real (Iio t)≤(scoreError value : ℝ) ∧
    (GumbelIdeal.score (Numeric.IEEE.real value)).real (Iio t)-
      (GumbelIdeal.score (Numeric.IEEE.real value)).real (Iio (t-(scoreError value : ℝ)))≤(scoreError value : ℝ) := by
  simp only [GumbelIdeal.open_cdf]
  constructor
  · have h := GumbelIdeal.cdf_difference (Numeric.IEEE.real value) (t+(scoreError value : ℝ)) t
    rw [add_sub_cancel_left,abs_of_nonneg (scoreError_nonnegative value)] at h
    exact (le_abs_self _).trans h
  · have h := GumbelIdeal.cdf_difference (Numeric.IEEE.real value) t (t-(scoreError value : ℝ))
    rw [sub_sub_cancel,abs_of_nonneg (scoreError_nonnegative value)] at h
    exact (le_abs_self _).trans h

def cdfError (value : Float) : ℚ := scoreError value+1/2^33

theorem float_closed_cdf (value : Float) (finite : value.isFinite=true)
    (bounded : |Numeric.IEEE.real value|≤1024) (t : ℝ) :
    |(floatScoreLaw value).real (Iic t)-(GumbelIdeal.score (Numeric.IEEE.real value)).real (Iic t)|≤
      (cdfError value : ℝ) := by
  have bound := BoundedCDFTransport.closed_approximate codeMeasure
    (fun code => Numeric.IEEE.real (score value code)) (fun code => Numeric.IEEE.real value+idealNoise code)
    (GumbelIdeal.score (Numeric.IEEE.real value)) (Measurable.of_discrete) (Measurable.of_discrete)
    (scoreError value : ℝ) ((1 : ℝ)/2^33)
    (Filter.Eventually.of_forall (score_error value finite bounded))
    (reference_closed value)
    (ideal_closed_increments value) t
  simpa only [floatScoreLaw,cdfError,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using bound

theorem float_open_cdf (value : Float) (finite : value.isFinite=true)
    (bounded : |Numeric.IEEE.real value|≤1024) (t : ℝ) :
    |(floatScoreLaw value).real (Iio t)-(GumbelIdeal.score (Numeric.IEEE.real value)).real (Iio t)|≤
      (cdfError value : ℝ) := by
  have bound := BoundedCDFTransport.open_approximate codeMeasure
    (fun code => Numeric.IEEE.real (score value code)) (fun code => Numeric.IEEE.real value+idealNoise code)
    (GumbelIdeal.score (Numeric.IEEE.real value)) (Measurable.of_discrete) (Measurable.of_discrete)
    (scoreError value : ℝ) ((1 : ℝ)/2^33)
    (Filter.Eventually.of_forall (score_error value finite bounded))
    (reference_open value)
    (ideal_open_increments value) t
  simpa only [floatScoreLaw,cdfError,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using bound

end Stochastic.GumbelMidpoint
