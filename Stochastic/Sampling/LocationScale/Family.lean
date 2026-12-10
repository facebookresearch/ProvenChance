-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.LocationScale.CDF
public import Stochastic.Sampling.Gaussian.FastEnclosure
public import Stochastic.Sampling.Laplace.Enclosure
@[expose] public section

namespace Stochastic.LocationScaleQuantile
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

inductive Family where
  | gaussian
  | laplace
  deriving DecidableEq

noncomputable def baseMeasure : Family → Measure ℝ
  | .gaussian => gaussianReal 0 (1 : ℝ≥0)
  | .laplace => LaplaceCDF.measure

noncomputable def baseCDF : Family → ℝ → ℝ
  | .gaussian => GaussianCDF.cdf
  | .laplace => LaplaceCDF.cdf

instance base_probability (family : Family) : IsProbabilityMeasure (baseMeasure family) := by
  cases family <;> unfold baseMeasure <;> infer_instance

instance base_nullSingleton (family : Family) : NullSingletonClass (baseMeasure family) := by
  cases family
  · exact nullSingletonClass_gaussianReal (by norm_num)
  · exact LaplaceCDF.nullSingleton

@[fun_prop] theorem baseCDF_measurable (family : Family) : Measurable (baseCDF family) := by
  cases family
  · exact GaussianCDF.cdf_measurable
  · exact LaplaceCDF.cdf_measurable

theorem baseCDF_strictMono (family : Family) : StrictMono (baseCDF family) := by
  cases family
  · exact GaussianCDF.cdf_strictMono
  · exact LaplaceCDF.cdf_strictMono

theorem baseCDF_positive (family : Family) (x : ℝ) : 0 < baseCDF family x := by
  cases family
  · exact GaussianCDF.cdf_positive x
  · exact LaplaceCDF.cdf_positive x

theorem baseCDF_lt_one (family : Family) (x : ℝ) : baseCDF family x < 1 := by
  cases family
  · exact GaussianCDF.cdf_lt_one x
  · exact LaplaceCDF.cdf_lt_one x

theorem baseCDF_measure (family : Family) (x : ℝ) :
    ProbabilityTheory.cdf (baseMeasure family) x = baseCDF family x := by
  cases family
  · rfl
  · exact LocationScaleCDF.laplace_cdf x

theorem base_uniform_law (family : Family) :
    (baseMeasure family).map (baseCDF family) = Probability.uniformUnit.measure := by
  cases family
  · exact GaussianCDF.uniform_law
  · exact LaplaceCDF.uniform_law

/-- The oracle evaluates the standardized boundary before IEEE rounding.
It uses the proved whole-line enclosures for the selected actual law. -/
def rawBounds : Family → ℚ → PartialCDFSearch.RawBounds
  | .gaussian => GaussianEnclosure.fastBounds
  | .laplace => LaplaceEnclosure.bounds

theorem rawBounds_sound (family : Family) (x : ℚ) :
    ((rawBounds family x).lower : ℝ) ≤ baseCDF family x ∧
      baseCDF family x ≤ ((rawBounds family x).upper : ℝ) := by
  cases family
  · exact GaussianEnclosure.fastBounds_sound x
  · exact LaplaceEnclosure.bounds_sound x

theorem rawBounds_central_width (family : Family) (x : ℚ)
    (hl : ExponentialEnclosure.tailBudget < (rawBounds family x).upper)
    (hu : (rawBounds family x).lower < 1-ExponentialEnclosure.tailBudget) :
    (rawBounds family x).upper-(rawBounds family x).lower ≤ ExponentialEnclosure.cdfBudget := by
  cases family
  · exact GaussianEnclosure.fastBounds_central_width x hl hu
  · exact LaplaceEnclosure.bounds_central_width x hl hu

end Stochastic.LocationScaleQuantile
