-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Privacy.LaplaceDensity
public import Stochastic.Sampling.LocationScale.Sampler
@[expose] public section

namespace Stochastic.Privacy.Laplace
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Translate the base-law dominance through a common location and scale.
The second location is obtained by an inverse-scale shift of the noise. -/
theorem location_shift_bound (q q' b : ℝ) (hb : 0 < b) :
    LocationScaleCDF.measure LaplaceCDF.measure q b ≤
      ENNReal.ofReal (Real.exp |(q' - q) / b|) •
        LocationScaleCDF.measure LaplaceCDF.measure q' b := by
  let h := (q' - q) / b
  have identity : (LaplaceCDF.measure.map (fun x => x + h)).map
      (LocationScaleCDF.affine q b) =
        LocationScaleCDF.measure LaplaceCDF.measure q' b := by
    rw [LocationScaleCDF.measure,
      Measure.map_map (g := LocationScaleCDF.affine q b) (f := fun x : ℝ => x + h)
        (LocationScaleCDF.affine_measurable q b)
        (measurable_id.add measurable_const)]
    congr 1
    funext x
    dsimp [Function.comp_def, LocationScaleCDF.affine, h]
    field_simp [hb.ne']
    ring
  have dominance := Measure.map_mono (shift_bound h)
    (LocationScaleCDF.affine_measurable q b)
  rw [Measure.map_smul _ (LocationScaleCDF.affine_measurable q b).aemeasurable,
    identity] at dominance
  exact dominance

/-- The exact continuous Laplace mechanism is pure epsilon-private for a
rational query and a positive rational scale. Sensitivity is on exact values. -/
theorem measure_bound (q q' : ℚ) (b : PositiveParameter) (delta : ℝ)
    (sensitivity : |(q : ℝ) - (q' : ℝ)| ≤ delta) (s : Set ℝ) :
    LocationScaleQuantile.measure .laplace ⟨q, b⟩ s ≤
      ENNReal.ofReal (Real.exp (delta / (b.value : ℝ))) *
        LocationScaleQuantile.measure .laplace ⟨q', b⟩ s := by
  have hb : 0 < (b.value : ℝ) := by exact_mod_cast b.positive
  have eps : |((q' : ℝ) - (q : ℝ)) / (b.value : ℝ)| ≤ delta / (b.value : ℝ) := by
    rw [abs_div, abs_of_pos hb, abs_sub_comm]
    exact div_le_div_of_nonneg_right sensitivity hb.le
  have scales : ENNReal.ofReal (Real.exp |((q' : ℝ) - (q : ℝ)) / (b.value : ℝ)|) ≤
      ENNReal.ofReal (Real.exp (delta / (b.value : ℝ))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr eps)
  have dominance := location_shift_bound (q : ℝ) (q' : ℝ) (b.value : ℝ) hb
  change LocationScaleCDF.measure LaplaceCDF.measure q b.value s ≤
    ENNReal.ofReal (Real.exp (delta / (b.value : ℝ))) *
      LocationScaleCDF.measure LaplaceCDF.measure q' b.value s
  exact (dominance s).trans (mul_le_mul_left scales _)

/-- Exact IEEE rounding preserves the pure privacy inequality, including
overflow outputs. No finite-range or positive-cell-mass premise is needed. -/
theorem rounded_bound (q q' : ℚ) (b : PositiveParameter) (delta : ℝ)
    (sensitivity : |(q : ℝ) - (q' : ℝ)| ≤ delta) (s : Set Float) :
    (LocationScaleQuantile.roundedLaw .laplace ⟨q, b⟩).toMeasure s ≤
      ENNReal.ofReal (Real.exp (delta / (b.value : ℝ))) *
        (LocationScaleQuantile.roundedLaw .laplace ⟨q', b⟩).toMeasure s := by
  rw [LocationScaleQuantile.roundedLaw_toMeasure,
    LocationScaleQuantile.roundedLaw_toMeasure]
  simpa only [add_zero] using postprocess
    (LocationScaleQuantile.measure .laplace ⟨q, b⟩)
    (LocationScaleQuantile.measure .laplace ⟨q', b⟩)
    (ENNReal.ofReal (Real.exp (delta / (b.value : ℝ)))) 0
    (fun t _ => by simpa using measure_bound q q' b delta sensitivity t)
    (IEEEUniform.ieeeRounded .nearest)
    (IEEEOracleMeasurable.measurable_ieeeRounded .nearest) s (MeasurableSet.of_discrete)

/-- Privacy for the existing total binary64 sampler on four independent
uniform words. Both numerical approximations are accounted for. -/
theorem binary64_bound (q q' : ℚ) (b : PositiveParameter) (delta : ℝ)
    (sensitivity : |(q : ℝ) - (q' : ℝ)| ≤ delta) (s : Set Float) :
    (LocationScaleQuantile.totalProgram .laplace ⟨q, b⟩).law.toMeasure s ≤
      ENNReal.ofReal (Real.exp (delta / (b.value : ℝ))) *
        (LocationScaleQuantile.totalProgram .laplace ⟨q', b⟩).law.toMeasure s +
      (1 + ENNReal.ofReal (Real.exp (delta / (b.value : ℝ)))) *
        ENNReal.ofReal (1 / 2^128) := by
  have left := LocationScaleQuantile.total_event_upper .laplace ⟨q, b⟩ s
  have right := LocationScaleQuantile.total_event_lower .laplace ⟨q', b⟩ s
  rw [← LocationScaleQuantile.roundedLaw_toMeasure] at left right
  have result := approximate_event _ _ _ _ _ _ _ 0 left
    (by simpa only [add_zero] using rounded_bound q q' b delta sensitivity s) right
  simpa only [zero_add, add_mul, one_mul] using result

end Stochastic.Privacy.Laplace
