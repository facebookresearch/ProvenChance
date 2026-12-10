-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Laplace.CDF
@[expose] public section

namespace Stochastic.LocationScaleCDF
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable def affine (location scale x : ℝ) : ℝ := location+scale*x
noncomputable def standardize (location scale x : ℝ) : ℝ := (x-location)/scale

@[fun_prop] theorem affine_measurable (location scale : ℝ) :
    Measurable (affine location scale) := by unfold affine; fun_prop

@[fun_prop] theorem standardize_measurable (location scale : ℝ) :
    Measurable (standardize location scale) := by unfold standardize; fun_prop

theorem standardize_affine (location scale : ℝ) (hs : scale ≠ 0) (x : ℝ) :
    standardize location scale (affine location scale x) = x := by
  unfold standardize affine
  field_simp [hs]
  ring

theorem affine_standardize (location scale : ℝ) (hs : scale ≠ 0) (x : ℝ) :
    affine location scale (standardize location scale x) = x := by
  unfold affine standardize
  field_simp [hs]
  ring

theorem affine_eq_iff (location scale : ℝ) (hs : scale ≠ 0) (z x : ℝ) :
    affine location scale z = x ↔ z = standardize location scale x := by
  constructor
  · intro h
    unfold standardize
    apply (eq_div_iff hs).2
    unfold affine at h
    linarith
  · intro h
    rw [h,affine_standardize location scale hs]

theorem preimage_Iic (location scale : ℝ) (hs : 0 < scale) (x : ℝ) :
    affine location scale ⁻¹' Iic x = Iic (standardize location scale x) := by
  ext z
  simp only [mem_preimage,mem_Iic,affine,standardize]
  rw [le_div_iff₀ hs]
  constructor <;> intro h <;> nlinarith

noncomputable def measure (base : Measure ℝ) (location scale : ℝ) : Measure ℝ :=
  base.map (affine location scale)

instance probability (base : Measure ℝ) [IsProbabilityMeasure base] (location scale : ℝ) :
    IsProbabilityMeasure (measure base location scale) where
  measure_univ := by
    rw [measure,Measure.map_apply (affine_measurable location scale) MeasurableSet.univ]
    simp

instance nullSingleton (base : Measure ℝ) [NullSingletonClass base]
    (location scale : ℝ) [Fact (scale ≠ 0)] :
    NullSingletonClass (measure base location scale) where
  measure_singleton x := by
    rw [measure,Measure.map_apply (affine_measurable location scale) (measurableSet_singleton x)]
    have hp : affine location scale ⁻¹' {x} = {standardize location scale x} := by
      ext z
      simp only [mem_preimage,mem_singleton_iff]
      exact affine_eq_iff location scale Fact.out z x
    rw [hp]
    simp

theorem cdf_measure (base : Measure ℝ) [IsProbabilityMeasure base]
    (location scale : ℝ) (hs : 0 < scale) (x : ℝ) :
    ProbabilityTheory.cdf (measure base location scale) x =
      ProbabilityTheory.cdf base (standardize location scale x) := by
  rw [cdf_eq_real,cdf_eq_real,measureReal_def,measureReal_def,measure,
    Measure.map_apply (affine_measurable location scale) measurableSet_Iic,
    preimage_Iic location scale hs]

noncomputable def cdf (baseCDF : ℝ → ℝ) (location scale x : ℝ) : ℝ :=
  baseCDF (standardize location scale x)

@[fun_prop] theorem cdf_measurable (baseCDF : ℝ → ℝ) (hc : Measurable baseCDF)
    (location scale : ℝ) : Measurable (cdf baseCDF location scale) :=
  hc.comp (standardize_measurable location scale)

theorem cdf_strictMono (baseCDF : ℝ → ℝ) (hc : StrictMono baseCDF)
    (location scale : ℝ) (hs : 0 < scale) : StrictMono (cdf baseCDF location scale) := by
  intro x y hxy
  apply hc
  exact div_lt_div_of_pos_right (sub_lt_sub_right hxy location) hs

theorem uniform_law (base : Measure ℝ) (baseCDF : ℝ → ℝ) (hc : Measurable baseCDF)
    (hu : base.map baseCDF = Probability.uniformUnit.measure)
    (location scale : ℝ) (hs : scale ≠ 0) :
    (measure base location scale).map (cdf baseCDF location scale) =
      Probability.uniformUnit.measure := by
  rw [measure,Measure.map_map (cdf_measurable baseCDF hc location scale)
    (affine_measurable location scale)]
  have he : cdf baseCDF location scale ∘ affine location scale = baseCDF := by
    funext x
    exact congrArg baseCDF (standardize_affine location scale hs x)
  rw [he]
  exact hu

/-- The transformed standard Gaussian is exactly Mathlib's Gaussian with
the supplied mean and variance scale squared, including extreme parameters. -/
theorem gaussian_measure (location scale : ℝ) :
    measure (gaussianReal 0 (1 : ℝ≥0)) location scale =
      gaussianReal location ⟨scale^2,sq_nonneg scale⟩ := by
  calc
    _ = ((gaussianReal 0 (1 : ℝ≥0)).map (fun x : ℝ => scale*x)).map
        (fun x : ℝ => location+x) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [gaussianReal_map_const_mul,gaussianReal_map_const_add]
      simp
      exact congrArg (gaussianReal location) (Subtype.ext rfl)

theorem laplace_cdf (x : ℝ) : ProbabilityTheory.cdf LaplaceCDF.measure x = LaplaceCDF.cdf x := by
  rw [cdf_eq_real,measureReal_def,LaplaceCDF.measure_Iic,
    ENNReal.toReal_ofReal (LaplaceCDF.cdf_positive x).le]

end Stochastic.LocationScaleCDF
