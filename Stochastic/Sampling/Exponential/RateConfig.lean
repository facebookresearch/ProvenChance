-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.PositiveParameter
public import Stochastic.Sampling.Exponential.RateCDF
public import Stochastic.Sampling.FullIEEE.Enclosure
public import Stochastic.Sampling.Exponential.Config
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ExponentialRateQuantile
open PartialCDFSearch
abbrev cells := Numeric.IEEEFullGrid.cells

def bounds (rate : PositiveParameter) (i : Nat) : RawBounds :=
  if i=0 then ⟨0,0⟩ else if cells ≤ i then ⟨1,1⟩
  else ExponentialFullBounds.bounds (rate.value*Numeric.IEEEFullGrid.boundary i)

theorem raw_bounds_sound (rate : PositiveParameter) (x : ℚ) :
    ((ExponentialFullBounds.bounds (rate.value*x)).lower : ℝ) ≤
      ExponentialRateCDF.actual rate.value x ∧
    ExponentialRateCDF.actual rate.value x ≤
      ((ExponentialFullBounds.bounds (rate.value*x)).upper : ℝ) := by
  rw [ExponentialRateCDF.actual_scaled]
  simpa only [Rat.cast_mul] using ExponentialFullBounds.bounds_sound (rate.value*x)

theorem bounds_zero (rate : PositiveParameter) : (bounds rate 0).upper = 0 := by
  simp [bounds]

theorem bounds_last (rate : PositiveParameter) : (bounds rate cells).lower = 1 := by
  have hn : cells ≠ 0 := Nat.ne_of_gt Numeric.IEEEFullGrid.cells_positive
  simp only [bounds,hn,↓reduceIte,le_refl]

theorem bounds_central_width (rate : PositiveParameter) (i : Nat) (hi : i < cells)
    (hl : ExponentialEnclosure.tailBudget < (bounds rate i).upper)
    (hu : (bounds rate i).lower < 1-ExponentialEnclosure.tailBudget) :
    (bounds rate i).upper-(bounds rate i).lower ≤ ExponentialEnclosure.cdfBudget := by
  by_cases hz : i = 0
  · subst i
    rw [bounds_zero] at hl
    have ht : (0 : ℚ) ≤ ExponentialEnclosure.tailBudget := by
      unfold ExponentialEnclosure.tailBudget
      positivity
    exact False.elim ((not_lt_of_ge ht) hl)
  · have hc : ¬ cells ≤ i := not_le.mpr hi
    simp only [bounds,hz,hc,↓reduceIte] at hl hu ⊢
    exact ExponentialFullBounds.bounds_central_width _ hl hu

def config (rate : PositiveParameter) : FullIEEESampler.Config where
  bounds := bounds rate
  tailBudget := ExponentialEnclosure.tailBudget
  cdfBudget := ExponentialEnclosure.cdfBudget
  tail_nonnegative := by unfold ExponentialEnclosure.tailBudget; positivity
  cdf_nonnegative := by unfold ExponentialEnclosure.cdfBudget; positivity
  zero_upper := bounds_zero rate
  last_lower := bounds_last rate
  central_width := bounds_central_width rate
  budget := ExponentialQuantile.rational_budget

end Stochastic.ExponentialRateQuantile
