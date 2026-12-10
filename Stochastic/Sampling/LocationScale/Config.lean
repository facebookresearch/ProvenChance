-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.PositiveParameter
public import Stochastic.Sampling.LocationScale.Family
public import Stochastic.Sampling.FullIEEE.Enclosure
public import Stochastic.Sampling.Exponential.Config
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.LocationScaleQuantile
open MeasureTheory ProbabilityTheory PartialCDFSearch

structure Parameters where
  location : ℚ
  scale : PositiveParameter

namespace Parameters

def fromRational (location scale : ℚ) : Option Parameters :=
  (PositiveParameter.fromRational scale).map (fun p => ⟨location,p⟩)

def fromFloat (location scale : Float) : Option Parameters :=
  (Numeric.rationalValue location).bind fun q =>
    (PositiveParameter.fromFloat scale).map (fun p => ⟨q,p⟩)

theorem float_decoding (location scale : Float) (parameters : Parameters)
    (h : fromFloat location scale = some parameters) :
    Numeric.rationalValue location = some parameters.location ∧
      PositiveParameter.fromFloat scale = some parameters.scale := by
  cases hl : Numeric.rationalValue location with
  | none => simp [fromFloat,hl] at h
  | some q =>
    cases hs : PositiveParameter.fromFloat scale with
    | none => simp [fromFloat,hl,hs] at h
    | some p =>
      have he : (⟨q,p⟩ : Parameters) = parameters := by
        simpa only [fromFloat,hl,hs,Option.bind_some,Option.map_some,Option.some.injEq] using h
      rw [← he]
      exact ⟨rfl,rfl⟩

theorem float_location (location scale : Float) (parameters : Parameters)
    (h : fromFloat location scale = some parameters) :
    Numeric.IEEE.real location = (parameters.location : ℝ) :=
  Numeric.IEEE.real_of_decode (float_decoding location scale parameters h).1

theorem float_scale (location scale : Float) (parameters : Parameters)
    (h : fromFloat location scale = some parameters) :
    Numeric.IEEE.real scale = (parameters.scale.value : ℝ) :=
  Numeric.IEEE.real_of_decode (PositiveParameter.float_value scale parameters.scale
    (float_decoding location scale parameters h).2)

end Parameters

noncomputable def measure (family : Family) (parameters : Parameters) : Measure ℝ :=
  LocationScaleCDF.measure (baseMeasure family) parameters.location parameters.scale.value

instance probability (family : Family) (parameters : Parameters) :
    IsProbabilityMeasure (measure family parameters) := by
  unfold measure
  infer_instance

instance nullSingleton (family : Family) (parameters : Parameters) :
    NullSingletonClass (measure family parameters) := by
  let _ : Fact ((parameters.scale.value : ℝ) ≠ 0) :=
    ⟨by exact_mod_cast parameters.scale.positive.ne'⟩
  unfold measure
  infer_instance

noncomputable def cdf (family : Family) (parameters : Parameters) : ℝ → ℝ :=
  LocationScaleCDF.cdf (baseCDF family) parameters.location parameters.scale.value

@[fun_prop] theorem cdf_measurable (family : Family) (parameters : Parameters) :
    Measurable (cdf family parameters) :=
  LocationScaleCDF.cdf_measurable _ (baseCDF_measurable family) _ _

theorem cdf_strictMono (family : Family) (parameters : Parameters) :
    StrictMono (cdf family parameters) :=
  LocationScaleCDF.cdf_strictMono _ (baseCDF_strictMono family) _ _
    (by exact_mod_cast parameters.scale.positive)

theorem cdf_positive (family : Family) (parameters : Parameters) (x : ℝ) :
    0 < cdf family parameters x := baseCDF_positive family _

theorem cdf_lt_one (family : Family) (parameters : Parameters) (x : ℝ) :
    cdf family parameters x < 1 := baseCDF_lt_one family _

theorem cdf_measure (family : Family) (parameters : Parameters) (x : ℝ) :
    ProbabilityTheory.cdf (measure family parameters) x = cdf family parameters x := by
  rw [measure,LocationScaleCDF.cdf_measure _ _ _
    (by exact_mod_cast parameters.scale.positive),baseCDF_measure]
  rfl

theorem uniform_law (family : Family) (parameters : Parameters) :
    (measure family parameters).map (cdf family parameters) = Probability.uniformUnit.measure :=
  LocationScaleCDF.uniform_law _ _ (baseCDF_measurable family) (base_uniform_law family) _ _
    (by exact_mod_cast parameters.scale.positive.ne')

theorem gaussian_measure (parameters : Parameters) : measure .gaussian parameters =
    gaussianReal parameters.location
      ⟨(parameters.scale.value : ℝ)^2,sq_nonneg (parameters.scale.value : ℝ)⟩ :=
  LocationScaleCDF.gaussian_measure _ _

/-- Exact rational standardization of a rounding boundary. -/
def point (parameters : Parameters) (x : ℚ) : ℚ :=
  (x-parameters.location)/parameters.scale.value

theorem point_cast (parameters : Parameters) (x : ℚ) : (point parameters x : ℝ) =
    LocationScaleCDF.standardize parameters.location parameters.scale.value x := by
  simp only [point,LocationScaleCDF.standardize,Rat.cast_div,Rat.cast_sub]

abbrev cells := Numeric.IEEEFullGrid.cells

def bounds (family : Family) (parameters : Parameters) (i : Nat) : RawBounds :=
  if i=0 then ⟨0,0⟩ else if cells ≤ i then ⟨1,1⟩
  else rawBounds family (point parameters (Numeric.IEEEFullGrid.boundary i))

theorem point_bounds_sound (family : Family) (parameters : Parameters) (x : ℚ) :
    ((rawBounds family (point parameters x)).lower : ℝ) ≤ cdf family parameters x ∧
      cdf family parameters x ≤ ((rawBounds family (point parameters x)).upper : ℝ) := by
  unfold cdf LocationScaleCDF.cdf
  rw [← point_cast]
  exact rawBounds_sound family (point parameters x)

theorem bounds_zero (family : Family) (parameters : Parameters) :
    (bounds family parameters 0).upper = 0 := by simp [bounds]

theorem bounds_last (family : Family) (parameters : Parameters) :
    (bounds family parameters cells).lower = 1 := by
  have hn : cells ≠ 0 := Nat.ne_of_gt Numeric.IEEEFullGrid.cells_positive
  simp only [bounds,hn,↓reduceIte,le_refl]

theorem bounds_central_width (family : Family) (parameters : Parameters) (i : Nat) (hi : i < cells)
    (hl : ExponentialEnclosure.tailBudget < (bounds family parameters i).upper)
    (hu : (bounds family parameters i).lower < 1-ExponentialEnclosure.tailBudget) :
    (bounds family parameters i).upper-(bounds family parameters i).lower ≤
      ExponentialEnclosure.cdfBudget := by
  by_cases hz : i = 0
  · subst i
    rw [bounds_zero] at hl
    have ht : (0 : ℚ) ≤ ExponentialEnclosure.tailBudget := by
      unfold ExponentialEnclosure.tailBudget
      positivity
    exact False.elim ((not_lt_of_ge ht) hl)
  · have hc : ¬cells ≤ i := not_le.mpr hi
    simp only [bounds,hz,hc,↓reduceIte] at hl hu ⊢
    exact rawBounds_central_width family _ hl hu

def config (family : Family) (parameters : Parameters) : FullIEEESampler.Config where
  bounds := bounds family parameters
  tailBudget := ExponentialEnclosure.tailBudget
  cdfBudget := ExponentialEnclosure.cdfBudget
  tail_nonnegative := by unfold ExponentialEnclosure.tailBudget; positivity
  cdf_nonnegative := by unfold ExponentialEnclosure.cdfBudget; positivity
  zero_upper := bounds_zero family parameters
  last_lower := bounds_last family parameters
  central_width := bounds_central_width family parameters
  budget := ExponentialQuantile.rational_budget

end Stochastic.LocationScaleQuantile
