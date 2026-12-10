-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gumbel.PreparedScores
public import Stochastic.Statistics.Gumbel.Location
public import Stochastic.Sampling.Gumbel.TotalVariation
@[expose] public section
namespace Stochastic.GumbelWeights
open Set MeasureTheory
open scoped BigOperators

def coordinateError {n : Nat} (profile : Profile n) (i : Fin (n+1)) : ℚ :=
  GumbelMidpoint.cdfError (profile.logits i)+34/2^53

theorem coordinate_error_real {n : Nat} (profile : Profile n) (i : Fin (n+1)) :
    (coordinateError profile i : ℝ)=(GumbelMidpoint.cdfError (profile.logits i) : ℝ)+(34 : ℝ)/2^53 := by
  simp only [coordinateError,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow]

theorem Profile.closed_cdf {n : Nat} (profile : Profile n) (i : Fin (n+1)) (t : ℝ) :
    |(GumbelMidpoint.floatScoreLaw (profile.logits i)).real (Iic t)-
      (GumbelIdeal.score (Real.log (Numeric.IEEE.real profile.weights[i.val]))).real (Iic t)|≤
      (coordinateError profile i : ℝ) := by
  rw [coordinate_error_real]
  have native := GumbelMidpoint.float_closed_cdf (profile.logits i) (profile.logits_finite i)
    ((profile.logits_bound i).trans (by norm_num)) t
  have location := GumbelIdeal.closed_location_difference (Numeric.IEEE.real (profile.logits i))
    (Real.log (Numeric.IEEE.real profile.weights[i.val])) t
  exact (abs_sub_le _ ((GumbelIdeal.score (Numeric.IEEE.real (profile.logits i))).real (Iic t)) _).trans
    (add_le_add native (location.trans (profile.log_error i)))

theorem Profile.open_cdf {n : Nat} (profile : Profile n) (i : Fin (n+1)) (t : ℝ) :
    |(GumbelMidpoint.floatScoreLaw (profile.logits i)).real (Iio t)-
      (GumbelIdeal.score (Real.log (Numeric.IEEE.real profile.weights[i.val]))).real (Iio t)|≤
      (coordinateError profile i : ℝ) := by
  rw [coordinate_error_real]
  have native := GumbelMidpoint.float_open_cdf (profile.logits i) (profile.logits_finite i)
    ((profile.logits_bound i).trans (by norm_num)) t
  have location := GumbelIdeal.open_location_difference (Numeric.IEEE.real (profile.logits i))
    (Real.log (Numeric.IEEE.real profile.weights[i.val])) t
  exact (abs_sub_le _ ((GumbelIdeal.score (Numeric.IEEE.real (profile.logits i))).real (Iio t)) _).trans
    (add_le_add native (location.trans (profile.log_error i)))

noncomputable def idealOutput {n : Nat} (profile : Profile n) : Measure (Fin (n+1)) :=
  (Measure.pi (fun i => GumbelIdeal.score (Real.log (Numeric.IEEE.real profile.weights[i.val])))).map OrderedArgmax.choose

instance ideal_probability {n : Nat} (profile : Profile n) : IsProbabilityMeasure (idealOutput profile) := by
  unfold idealOutput
  infer_instance

def errorBudget {n : Nat} (profile : Profile n) : ℚ := min 1 (∑ i,coordinateError profile i)

theorem Profile.output_event_bound {n : Nat} (profile : Profile n) (labels : Set (Fin (n+1))) :
    |(GumbelMidpoint.kernel profile.logits).law.toMeasure.real labels-(idealOutput profile).real labels|≤
      (errorBudget profile : ℝ) := by
  rw [GumbelMidpoint.kernel_law,idealOutput,errorBudget,Rat.cast_min,Rat.cast_one,Rat.cast_sum]
  apply le_min
  · have left := measureReal_le_one (μ := GumbelMidpoint.kernel profile.logits |>.law.toMeasure) (s := labels)
    have right := measureReal_le_one (μ := idealOutput profile) (s := labels)
    have left_nonnegative := measureReal_nonneg (μ := GumbelMidpoint.kernel profile.logits |>.law.toMeasure) (s := labels)
    have right_nonnegative := measureReal_nonneg (μ := idealOutput profile) (s := labels)
    rw [GumbelMidpoint.kernel_law] at left left_nonnegative
    unfold idealOutput at right right_nonnegative
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · apply OrderedArgmax.output_event_bound
    · intro i
      rw [coordinate_error_real]
      have nonnegative := GumbelMidpoint.scoreError_nonnegative (profile.logits i)
      unfold GumbelMidpoint.cdfError
      push_cast
      positivity
    · exact fun i t => profile.closed_cdf i t
    · exact fun i t => profile.open_cdf i t

end Stochastic.GumbelWeights
