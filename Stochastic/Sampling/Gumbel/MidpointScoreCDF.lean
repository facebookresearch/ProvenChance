-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.Gumbel.UniformTransform
public import Stochastic.Sampling.Gumbel.LogRange
@[expose] public section
namespace Stochastic.GumbelIdeal
open Set MeasureTheory

noncomputable def midpointScore (logit : ℝ) : Measure ℝ :=
  (GumbelMidpoint.program.law.toMeasure.map Numeric.IEEE.real).map (transform logit)

instance midpoint_probability (logit : ℝ) : IsProbabilityMeasure (midpointScore logit) := by
  unfold midpointScore
  infer_instance

theorem midpoint_closed (logit t : ℝ) :
    |(midpointScore logit).real (Iic t)-(score logit).real (Iic t)|≤(1 : ℝ)/2^33 := by
  have event : (midpointScore logit).real (Iic t)=
      (GumbelMidpoint.program.law.toMeasure.map Numeric.IEEE.real).real
        (Iic (Real.exp (-Real.exp (logit-t)))) := by
    rw [midpointScore,GumbelMidpoint.real_law,Measure.map_map (by unfold transform; fun_prop) (by fun_prop),
      map_measureReal_apply (by unfold transform; fun_prop) measurableSet_Iic,
      map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    exact threshold_closed logit _ t (GumbelMidpoint.point_positive _)
      (GumbelMidpoint.point_less_one _)
  rw [event,closed_cdf]
  have bound := GumbelMidpoint.closed_cdf (Real.exp (-Real.exp (logit-t)))
  rw [uniform_closed _ (cdf_inside logit t)] at bound
  exact bound

theorem midpoint_open (logit t : ℝ) :
    |(midpointScore logit).real (Iio t)-(score logit).real (Iio t)|≤(1 : ℝ)/2^33 := by
  have event : (midpointScore logit).real (Iio t)=
      (GumbelMidpoint.program.law.toMeasure.map Numeric.IEEE.real).real
        (Iio (Real.exp (-Real.exp (logit-t)))) := by
    rw [midpointScore,GumbelMidpoint.real_law,Measure.map_map (by unfold transform; fun_prop) (by fun_prop),
      map_measureReal_apply (by unfold transform; fun_prop) measurableSet_Iio,
      map_measureReal_apply (by fun_prop) measurableSet_Iio]
    congr 1
    ext x
    exact threshold_open logit _ t (GumbelMidpoint.point_positive _)
      (GumbelMidpoint.point_less_one _)
  rw [event,open_cdf]
  have bound := GumbelMidpoint.open_cdf (Real.exp (-Real.exp (logit-t)))
  rw [uniform_open _ (cdf_inside logit t)] at bound
  exact bound

end Stochastic.GumbelIdeal
