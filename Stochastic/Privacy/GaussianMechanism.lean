-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Privacy.GaussianDensity
public import Stochastic.Privacy.GaussianTail
public import Stochastic.Sampling.LocationScale.Sampler
@[expose] public section

namespace Stochastic.Privacy.Gaussian
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def variance (scale : PositiveParameter) : ℝ≥0 :=
  ⟨(scale.value : ℝ) ^ 2, sq_nonneg _⟩

theorem variance_positive (scale : PositiveParameter) : 0 < (variance scale : ℝ) := by
  have positive : 0 < (scale.value : ℝ) := by exact_mod_cast scale.positive
  exact sq_pos_of_pos positive

noncomputable def tailError (radius variance : ℝ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal (Real.exp (-(radius ^ 2) / (2 * variance)))

/-- An explicit Gaussian mechanism bound valid for every positive scale.
Its parameters are epsilon = ΔR/σ² + Δ²/(2σ²) and
delta = 2 exp(-R²/(2σ²)). No ideal privacy theorem is assumed. -/
theorem measure_bound (q q' : ℚ) (scale : PositiveParameter) (sensitivity radius : ℝ)
    (sensitivity_nonnegative : 0 ≤ sensitivity) (radius_nonnegative : 0 ≤ radius)
    (adjacent : |(q : ℝ) - (q' : ℝ)| ≤ sensitivity)
    (event : Set ℝ) (measurable : MeasurableSet event) :
    LocationScaleQuantile.measure .gaussian ⟨q, scale⟩ event ≤
      ENNReal.ofReal (Real.exp (epsilon sensitivity radius (variance scale))) *
        LocationScaleQuantile.measure .gaussian ⟨q', scale⟩ event +
      tailError radius (variance scale) := by
  rw [LocationScaleQuantile.gaussian_measure, LocationScaleQuantile.gaussian_measure]
  exact (measure_bound_exception q q' (variance scale) (variance_positive scale)
    sensitivity radius sensitivity_nonnegative radius_nonnegative adjacent event measurable).trans
      (add_le_add le_rfl (absolute_tail q (variance scale) (variance_positive scale)
        radius radius_nonnegative))

/-- Measurable IEEE rounding preserves the Gaussian privacy inequality,
including the two overflow outputs. -/
theorem rounded_bound (q q' : ℚ) (scale : PositiveParameter) (sensitivity radius : ℝ)
    (sensitivity_nonnegative : 0 ≤ sensitivity) (radius_nonnegative : 0 ≤ radius)
    (adjacent : |(q : ℝ) - (q' : ℝ)| ≤ sensitivity) (event : Set Float) :
    (LocationScaleQuantile.roundedLaw .gaussian ⟨q, scale⟩).toMeasure event ≤
      ENNReal.ofReal (Real.exp (epsilon sensitivity radius (variance scale))) *
        (LocationScaleQuantile.roundedLaw .gaussian ⟨q', scale⟩).toMeasure event +
      tailError radius (variance scale) := by
  rw [LocationScaleQuantile.roundedLaw_toMeasure, LocationScaleQuantile.roundedLaw_toMeasure]
  exact postprocess (LocationScaleQuantile.measure .gaussian ⟨q, scale⟩)
    (LocationScaleQuantile.measure .gaussian ⟨q', scale⟩) _ _
    (measure_bound q q' scale sensitivity radius sensitivity_nonnegative radius_nonnegative adjacent)
    (IEEEUniform.ieeeRounded .nearest) (IEEEOracleMeasurable.measurable_ieeeRounded .nearest)
    event MeasurableSet.of_discrete

/-- Privacy of the existing total four-word binary64 Gaussian sampler.
The exact real privacy slack and both numerical errors are explicit. -/
theorem binary64_bound (q q' : ℚ) (scale : PositiveParameter) (sensitivity radius : ℝ)
    (sensitivity_nonnegative : 0 ≤ sensitivity) (radius_nonnegative : 0 ≤ radius)
    (adjacent : |(q : ℝ) - (q' : ℝ)| ≤ sensitivity) (event : Set Float) :
    (LocationScaleQuantile.totalProgram .gaussian ⟨q, scale⟩).law.toMeasure event ≤
      ENNReal.ofReal (Real.exp (epsilon sensitivity radius (variance scale))) *
        (LocationScaleQuantile.totalProgram .gaussian ⟨q', scale⟩).law.toMeasure event +
      (tailError radius (variance scale) +
        (1 + ENNReal.ofReal (Real.exp (epsilon sensitivity radius (variance scale)))) *
          ENNReal.ofReal (1 / 2^128)) := by
  have left := LocationScaleQuantile.total_event_upper .gaussian ⟨q, scale⟩ event
  have right := LocationScaleQuantile.total_event_lower .gaussian ⟨q', scale⟩ event
  rw [← LocationScaleQuantile.roundedLaw_toMeasure] at left right
  have bound := approximate_event _ _ _ _ _ _ _ _ left
    (rounded_bound q q' scale sensitivity radius sensitivity_nonnegative radius_nonnegative
      adjacent event) right
  simpa only [add_mul, one_mul, add_assoc] using bound

/-- The same inequality is about the actual executable word function, rather
than only about an ideal real-arithmetic mechanism. -/
theorem word_bound (q q' : ℚ) (scale : PositiveParameter) (sensitivity radius : ℝ)
    (sensitivity_nonnegative : 0 ≤ sensitivity) (radius_nonnegative : 0 ≤ radius)
    (adjacent : |(q : ℝ) - (q' : ℝ)| ≤ sensitivity) (event : Set Float) :
    ((EntropyVector.seedProgram 4).law.map
      (LocationScaleQuantile.totalOutput .gaussian ⟨q, scale⟩)).toMeasure event ≤
      ENNReal.ofReal (Real.exp (epsilon sensitivity radius (variance scale))) *
        ((EntropyVector.seedProgram 4).law.map
          (LocationScaleQuantile.totalOutput .gaussian ⟨q', scale⟩)).toMeasure event +
      (tailError radius (variance scale) +
        (1 + ENNReal.ofReal (Real.exp (epsilon sensitivity radius (variance scale)))) *
          ENNReal.ofReal (1 / 2^128)) := by
  rw [← LocationScaleQuantile.totalProgram_law, ← LocationScaleQuantile.totalProgram_law]
  exact binary64_bound q q' scale sensitivity radius sensitivity_nonnegative radius_nonnegative
    adjacent event

end Stochastic.Privacy.Gaussian
