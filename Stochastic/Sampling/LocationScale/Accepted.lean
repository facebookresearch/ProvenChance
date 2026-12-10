-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.LocationScale.Config
public import Stochastic.Sampling.FullIEEE.Distance
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.LocationScaleQuantile
open MeasureTheory ProbabilityTheory PartialCDFSearch Set

theorem accepted_rounds (family : Family) (parameters : Parameters) (x : ℝ)
    (hx : x ∉ range (fun q : ℚ => (q : ℝ)))
    (ticket : Fin (2^256)) (hcell : cdf family parameters x ∈ UnitUniform.cell ticket)
    (i : Fin cells) (hi : FullIEEESampler.ticketOutput (config family parameters) ticket = some i) :
    Numeric.IEEEFullGrid.native i = IEEEUniform.ieeeRounded .nearest x := by
  have hb := FullIEEESampler.ticketOutput_enclosure (config family parameters) ticket i hi
  change (bounds family parameters i.val).upper ≤ (ticket.val : ℚ)/2^256 ∧
    ((ticket.val : ℚ)+1)/2^256 ≤ (bounds family parameters (i.val+1)).lower at hb
  have hbl := Rat.cast_le (K := ℝ).mpr hb.1
  have hbu := Rat.cast_le (K := ℝ).mpr hb.2
  push_cast at hbl hbu
  simp only [UnitUniform.cell,mem_Ico,Nat.cast_pow,Nat.cast_ofNat] at hcell
  apply Numeric.IEEEFullGrid.rounds i x
  · intro hp
    have hz : i.val ≠ 0 := Nat.ne_of_gt hp
    have hc : ¬cells ≤ i.val := not_le.mpr i.isLt
    have hs : cdf family parameters (Numeric.IEEEFullGrid.boundary i.val) ≤
        ((bounds family parameters i.val).upper : ℝ) := by
      simpa only [bounds,hz,hc,↓reduceIte] using
        (point_bounds_sound family parameters (Numeric.IEEEFullGrid.boundary i.val)).2
    have hcomparison := (hs.trans hbl).trans hcell.1
    have hl : (Numeric.IEEEFullGrid.boundary i.val : ℝ) ≤ x :=
      (cdf_strictMono family parameters).le_iff_le.mp hcomparison
    have hne : (Numeric.IEEEFullGrid.boundary i.val : ℝ) ≠ x :=
      fun he => hx ⟨Numeric.IEEEFullGrid.boundary i.val,he⟩
    exact lt_of_le_of_ne hl hne
  · intro hp
    have hz : i.val+1 ≠ 0 := by omega
    have hc : ¬cells ≤ i.val+1 := not_le.mpr hp
    have hs : ((bounds family parameters (i.val+1)).lower : ℝ) ≤
        cdf family parameters (Numeric.IEEEFullGrid.boundary (i.val+1)) := by
      simpa only [bounds,hz,hc,↓reduceIte] using
        (point_bounds_sound family parameters (Numeric.IEEEFullGrid.boundary (i.val+1))).1
    have hcomparison := hcell.2.trans_le (hbu.trans hs)
    exact (cdf_strictMono family parameters).lt_iff_lt.mp hcomparison

noncomputable def model (family : Family) (parameters : Parameters) :
    FullIEEESampler.Model (config family parameters) where
  source := Probability.ofMeasure (measure family parameters)
  cdf := cdf family parameters
  cdf_measurable := cdf_measurable family parameters
  uniform_law := uniform_law family parameters
  accepted_rounds := by
    have h := (countable_range (fun q : ℚ => (q : ℝ))).ae_notMem (measure family parameters)
    filter_upwards [h] with x hx
    intro ticket hcell i hi
    exact accepted_rounds family parameters x hx ticket hcell i hi

end Stochastic.LocationScaleQuantile
