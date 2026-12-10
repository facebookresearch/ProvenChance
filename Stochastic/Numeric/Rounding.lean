-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.Budget
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace Stochastic.Numeric.Budget

/-- Round a propagated radius upward to a fixed rational grid. This prevents
nonlinear interval operations from repeatedly multiplying old denominators. -/
def roundRadius (denominator : Nat) (radius : ℚ) : ℚ :=
  (Int.ceil (radius * denominator) : ℚ) / denominator

theorem roundRadius_ge (denominator : Nat) (hd : 0 < denominator) (radius : ℚ) :
    radius ≤ roundRadius denominator radius := by
  unfold roundRadius
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
  exact Int.le_ceil _

theorem roundRadius_lt (denominator : Nat) (hd : 0 < denominator) (radius : ℚ) :
    roundRadius denominator radius < radius + 1/(denominator : ℚ) := by
  unfold roundRadius
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hd)).mpr
  have h := Int.ceil_lt_add_one (radius * denominator)
  have he : (radius + 1/(denominator : ℚ)) * denominator = radius*denominator+1 := by
    field_simp
  rw [he]
  exact h

def Value.round (value : Value) (denominator : Nat) (hd : 0 < denominator) : Value :=
  ⟨value.floating, value.represented, value.decoding, roundRadius denominator value.radius,
    value.nonneg.trans (roundRadius_ge denominator hd _)⟩

theorem Value.round_related (value : Value) (denominator : Nat) (hd : 0 < denominator)
    (x : ℝ) (h : value.Related x) : (value.round denominator hd).Related x := by
  exact h.trans (Rat.cast_le.mpr (roundRadius_ge denominator hd value.radius))

end Stochastic.Numeric.Budget
