-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.RateConfig
public import Stochastic.Sampling.FullIEEE.Distance
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ExponentialRateQuantile
open MeasureTheory ProbabilityTheory PartialCDFSearch Set

theorem accepted_rounds (rate : PositiveParameter) (x : ℝ) (hx0 : 0 ≤ x)
    (hx : x ∉ range (fun q : ℚ => (q : ℝ)))
    (ticket : Fin (2^256)) (hcell : ExponentialRateCDF.actual rate.value x ∈ UnitUniform.cell ticket)
    (i : Fin cells) (hi : FullIEEESampler.ticketOutput (config rate) ticket = some i) :
    Numeric.IEEEFullGrid.native i = IEEEUniform.ieeeRounded .nearest x := by
  have hr : (0 : ℝ) < rate.value := by exact_mod_cast rate.positive
  have hb := FullIEEESampler.ticketOutput_enclosure (config rate) ticket i hi
  change (bounds rate i.val).upper ≤ (ticket.val : ℚ)/2^256 ∧
    ((ticket.val : ℚ)+1)/2^256 ≤ (bounds rate (i.val+1)).lower at hb
  have hbl := Rat.cast_le (K := ℝ).mpr hb.1
  have hbu := Rat.cast_le (K := ℝ).mpr hb.2
  push_cast at hbl hbu
  simp only [UnitUniform.cell,mem_Ico,Nat.cast_pow,Nat.cast_ofNat] at hcell
  apply Numeric.IEEEFullGrid.rounds i x
  · intro hp
    have hz : i.val ≠ 0 := Nat.ne_of_gt hp
    have hc : ¬cells ≤ i.val := not_le.mpr i.isLt
    have hs : ExponentialRateCDF.actual rate.value (Numeric.IEEEFullGrid.boundary i.val) ≤
        ((bounds rate i.val).upper : ℝ) := by
      simpa only [bounds,hz,hc,↓reduceIte] using
        (raw_bounds_sound rate (Numeric.IEEEFullGrid.boundary i.val)).2
    have hcomparison := (hs.trans hbl).trans hcell.1
    have hl : (Numeric.IEEEFullGrid.boundary i.val : ℝ) ≤ x := by
      by_cases hmid : 0 ≤ (Numeric.IEEEFullGrid.boundary i.val : ℝ)
      · rw [ExponentialRateCDF.actual_of_nonnegative rate.value hr _ hmid,
          ExponentialRateCDF.actual_of_nonnegative rate.value hr x hx0] at hcomparison
        exact (ExponentialRateCDF.cdf_strictMono rate.value hr).le_iff_le.mp hcomparison
      · exact (lt_of_not_ge hmid).le.trans hx0
    have hne : (Numeric.IEEEFullGrid.boundary i.val : ℝ) ≠ x :=
      fun he => hx ⟨Numeric.IEEEFullGrid.boundary i.val,he⟩
    exact lt_of_le_of_ne hl hne
  · intro hp
    have hz : i.val+1 ≠ 0 := by omega
    have hc : ¬cells ≤ i.val+1 := not_le.mpr hp
    have hs : ((bounds rate (i.val+1)).lower : ℝ) ≤
        ExponentialRateCDF.actual rate.value (Numeric.IEEEFullGrid.boundary (i.val+1)) := by
      simpa only [bounds,hz,hc,↓reduceIte] using
        (raw_bounds_sound rate (Numeric.IEEEFullGrid.boundary (i.val+1))).1
    have hcomparison := hcell.2.trans_le (hbu.trans hs)
    have hpositive : 0 <
        ExponentialRateCDF.actual rate.value (Numeric.IEEEFullGrid.boundary (i.val+1)) :=
      (ExponentialRateCDF.actual_nonnegative rate.value x).trans_lt hcomparison
    have hmid : 0 ≤ (Numeric.IEEEFullGrid.boundary (i.val+1) : ℝ) :=
      ((ExponentialRateCDF.actual_positive_iff rate.value hr _).mp hpositive).le
    rw [ExponentialRateCDF.actual_of_nonnegative rate.value hr x hx0,
      ExponentialRateCDF.actual_of_nonnegative rate.value hr _ hmid] at hcomparison
    exact (ExponentialRateCDF.cdf_strictMono rate.value hr).lt_iff_lt.mp hcomparison

noncomputable def model (rate : PositiveParameter) : FullIEEESampler.Model (config rate) :=
  let hr : (0 : ℝ) < rate.value := by exact_mod_cast rate.positive
  let _ : Fact ((0 : ℝ) < rate.value) := ⟨hr⟩
  { source := Probability.ofMeasure (expMeasure rate.value)
    cdf := ExponentialRateCDF.actual rate.value
    cdf_measurable := ExponentialRateCDF.actual_measurable rate.value
    uniform_law := ExponentialRateCDF.actual_uniform_law rate.value hr
    accepted_rounds := by
      have h := (countable_range (fun q : ℚ => (q : ℝ))).ae_notMem (expMeasure rate.value)
      filter_upwards [ExponentialRateCDF.ae_nonnegative rate.value hr,h] with x hx0 hx
      intro ticket hcell i hi
      exact accepted_rounds rate x hx0 hx ticket hcell i hi }

end Stochastic.ExponentialRateQuantile
