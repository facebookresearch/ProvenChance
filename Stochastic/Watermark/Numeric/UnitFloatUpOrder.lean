-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Watermark.Numeric.UnitFloatUp
@[expose] public section

namespace Stochastic.Numeric.UnitFloatUp
open IEEEUnit

/-- The upward adapter returns the least representable upper bound, including
subnormals and one. Its output cannot exceed a representable probability cap. -/
theorem minimal (q : Input) (upper : Code) (hupper : q.rational ≤ value upper) :
    code q ≤ upper := by
  unfold code
  by_cases h : q.rational = 1
  · rw [dite_eq_left h]
    apply value_strictMono.le_iff_le.mp
    rw [value_one]
    simpa only [h] using hupper
  · rw [dite_eq_right h]
    dsimp only
    split_ifs with hlow
    · exact value_strictMono.le_iff_le.mp
        ((lowerCode_cell q (lt_of_le_of_ne q.atMostOne h)).1.trans hupper)
    · have hl : value (lowerCode q (lt_of_le_of_ne q.atMostOne h)) < value upper :=
        (lt_of_not_ge hlow).trans_le hupper
      have hc := value_strictMono.lt_iff_lt.mp hl
      change (lowerCode q (lt_of_le_of_ne q.atMostOne h)).val+1 ≤ upper.val
      exact Nat.succ_le_of_lt hc

theorem bounded (q : Input) (upper : Code) (hupper : q.rational ≤ value upper) :
    IEEE.observed (native q) ≤ value upper := by
  rw [observed]
  exact value_strictMono.monotone (minimal q upper hupper)

end Stochastic.Numeric.UnitFloatUp
