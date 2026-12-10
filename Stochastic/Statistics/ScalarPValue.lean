-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Probability
public import Mathlib.Order.UpperLower.Basic
@[expose] public section

namespace Stochastic.ScalarPValue
open MeasureTheory Set

/-- Upper rejection sets of one scalar statistic are nested. Their union has
the larger event mass, so combining antitone calibrated bounds on this same
statistic does not spend a union-bound factor. -/
theorem min_calibrated {Ω S : Type*} [LinearOrder S] (law : OuterMeasure Ω)
    (score : Ω → S) (left right : S → ℝ) (hl : Antitone left) (hr : Antitone right)
    (alpha : ℝ) (bound : ENNReal)
    (hleft : law {value | left (score value) ≤ alpha} ≤ bound)
    (hright : law {value | right (score value) ≤ alpha} ≤ bound) :
    law {value | min (left (score value)) (right (score value)) ≤ alpha} ≤ bound := by
  have hL : IsUpperSet {s | left s ≤ alpha} := by
    intro s t hst hs
    exact (hl hst).trans hs
  have hR : IsUpperSet {s | right s ≤ alpha} := by
    intro s t hst hs
    exact (hr hst).trans hs
  rcases hL.total hR with h | h
  · apply (law.mono (show {value | min (left (score value)) (right (score value)) ≤ alpha} ⊆
        {value | right (score value) ≤ alpha} from ?_)).trans hright
    intro value hv
    change min (left (score value)) (right (score value)) ≤ alpha at hv
    rcases min_le_iff.mp hv with hv | hv
    · exact h hv
    · exact hv
  · apply (law.mono (show {value | min (left (score value)) (right (score value)) ≤ alpha} ⊆
        {value | left (score value) ≤ alpha} from ?_)).trans hleft
    intro value hv
    change min (left (score value)) (right (score value)) ≤ alpha at hv
    rcases min_le_iff.mp hv with hv | hv
    · exact hv
    · exact h hv

end Stochastic.ScalarPValue
