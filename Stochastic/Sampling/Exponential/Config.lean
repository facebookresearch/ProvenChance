-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.FullBounds
public import Stochastic.Sampling.BoundedIEEE.Config
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ExponentialQuantile
open PartialCDFSearch BoundedIEEESampler
abbrev cells := Numeric.IEEESigned.cells

def bounds (i : Nat) : RawBounds :=
  if i=0 then ⟨0,0⟩ else if cells ≤ i then ⟨1,1⟩
  else ExponentialFullBounds.bounds (Numeric.IEEESigned.midpoint i)

theorem bounds_zero : (bounds 0).upper = 0 := by simp [bounds]

theorem bounds_last : (bounds cells).lower = 1 := by
  have hn : cells ≠ 0 := Nat.ne_of_gt Numeric.IEEESigned.cells_positive
  simp only [bounds,hn,↓reduceIte,le_refl]

theorem bounds_central_width (i : Nat) (hi : i < cells)
    (hl : ExponentialEnclosure.tailBudget < (bounds i).upper)
    (hu : (bounds i).lower < 1-ExponentialEnclosure.tailBudget) :
    (bounds i).upper-(bounds i).lower ≤ ExponentialEnclosure.cdfBudget := by
  by_cases hz : i = 0
  · subst i
    rw [bounds_zero] at hl
    have ht : (0 : ℚ) ≤ ExponentialEnclosure.tailBudget := by
      unfold ExponentialEnclosure.tailBudget
      positivity
    exact False.elim ((not_lt_of_ge ht) hl)
  · have hc : ¬ cells ≤ i := not_le.mpr hi
    simp only [bounds,hz,hc,↓reduceIte] at hl hu ⊢
    exact ExponentialFullBounds.bounds_central_width (Numeric.IEEESigned.midpoint i) hl hu

set_option maxRecDepth 4096 in
theorem rational_budget :
    (2 : ℚ)*(ExponentialEnclosure.tailBudget+1/2^256)+
      2^64*(ExponentialEnclosure.cdfBudget+2/2^256) ≤ 1/2^128 := by
  with_unfolding_all decide

def config : Config where
  bounds := bounds
  tailBudget := ExponentialEnclosure.tailBudget
  cdfBudget := ExponentialEnclosure.cdfBudget
  tail_nonnegative := by unfold ExponentialEnclosure.tailBudget; positivity
  cdf_nonnegative := by unfold ExponentialEnclosure.cdfBudget; positivity
  zero_upper := bounds_zero
  last_lower := bounds_last
  central_width := bounds_central_width
  budget := rational_budget

end Stochastic.ExponentialQuantile
