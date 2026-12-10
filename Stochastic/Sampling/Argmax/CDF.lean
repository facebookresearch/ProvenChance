-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Argmax.Events
public import Stochastic.Analysis.CDFTransport.FiniteProduct
@[expose] public section
namespace Stochastic.OrderedArgmax
open MeasureTheory Set
open scoped BigOperators

/-- A full output-event guarantee, including every tie of the actual score
distribution. It costs the sum of univariate open/closed CDF errors. -/
theorem output_event_bound {n : Nat} (actual ideal : Fin (n+1) → Measure ℝ)
    [∀ i,IsProbabilityMeasure (actual i)] [∀ i,IsProbabilityMeasure (ideal i)]
    (error : Fin (n+1) → ℝ) (nonnegative : ∀ i,0≤error i)
    (closed : ∀ i t,|(actual i).real (Iic t)-(ideal i).real (Iic t)|≤error i)
    (opened : ∀ i t,|(actual i).real (Iio t)-(ideal i).real (Iio t)|≤error i)
    (labels : Set (Fin (n+1))) :
    |((Measure.pi actual).map choose).real labels-((Measure.pi ideal).map choose).real labels|≤
      ∑ i,error i := by
  rw [map_measureReal_apply (measurable_choose n) (MeasurableSet.of_discrete),
    map_measureReal_apply (measurable_choose n) (MeasurableSet.of_discrete)]
  apply ProductOrderTransport.pi_event_bound (n+1) actual ideal error nonnegative closed opened _
    ((measurable_choose n) (MeasurableSet.of_discrete))
  intro index values
  exact update_event_monotone values index labels

end Stochastic.OrderedArgmax
