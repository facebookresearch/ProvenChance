-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.Partition
public import Stochastic.Sampling.BoundedIEEE.Law
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.ExponentialQuantile
open MeasureTheory ProbabilityTheory PartialCDFSearch Set

theorem accepted_rounds (x : ℝ) (hx0 : 0 ≤ x) (hx : x ∉ range (fun q : ℚ => (q : ℝ)))
    (ticket : Fin (2^256)) (hcell : ExponentialCDF.actual x ∈ UnitUniform.cell ticket)
    (i : Fin cells) (hi : BoundedIEEESampler.ticketOutput config ticket = some i) :
    Numeric.IEEESigned.native i = IEEEUniform.ieeeRounded .nearest x := by
  have hraw := gated_output_sound cells 64 Numeric.IEEESigned.cells_positive bounds
    ExponentialEnclosure.tailBudget ticket i hi
  have hc := output_sound partition 64 bounds bounds_sound ticket (ExponentialCDF.actual x) hcell i hraw
  have hp := accepted_interior ticket i hi
  have hz : i.val ≠ 0 := Nat.ne_of_gt hp.1
  have hc' : ¬cells ≤ i.val := not_le.mpr i.isLt
  have hzs : i.val+1 ≠ 0 := by omega
  have hcs : ¬cells ≤ i.val+1 := not_le.mpr hp.2
  simp only [partition,cut,hz,hc',hzs,hcs,↓reduceIte] at hc
  rw [ExponentialCDF.actual_of_nonnegative x hx0] at hc
  have hupper : 0 < ExponentialCDF.actual (Numeric.IEEESigned.midpoint (i.val+1)) :=
    (ExponentialCDF.cdf_nonnegative hx0).trans_lt hc.2
  have hupper0 : 0 ≤ (Numeric.IEEESigned.midpoint (i.val+1) : ℝ) :=
    ((ExponentialCDF.actual_positive_iff _).mp hupper).le
  rw [ExponentialCDF.actual_of_nonnegative _ hupper0] at hc
  have hl : (Numeric.IEEESigned.midpoint i.val : ℝ) ≤ x := by
    by_cases hmid : 0 ≤ (Numeric.IEEESigned.midpoint i.val : ℝ)
    · rw [ExponentialCDF.actual_of_nonnegative _ hmid] at hc
      exact ExponentialCDF.cdf_strictMono.le_iff_le.mp hc.1
    · exact (lt_of_not_ge hmid).le.trans hx0
  have hne : (Numeric.IEEESigned.midpoint i.val : ℝ) ≠ x :=
    fun he => hx ⟨Numeric.IEEESigned.midpoint i.val,he⟩
  have hu : x < (Numeric.IEEESigned.midpoint (i.val+1) : ℝ) :=
    ExponentialCDF.cdf_strictMono.lt_iff_lt.mp hc.2
  exact Numeric.IEEESigned.nearest_interior i x hp.1 (lt_of_le_of_ne hl hne) hu

noncomputable def model : BoundedIEEESampler.Model config where
  source := Probability.ofMeasure (expMeasure 1)
  cdf := ExponentialCDF.actual
  cdf_measurable := ExponentialCDF.actual_measurable
  uniform_law := ExponentialCDF.actual_uniform_law
  accepted_rounds := by
    have h := (countable_range (fun q : ℚ => (q : ℝ))).ae_notMem (expMeasure 1)
    filter_upwards [ExponentialCDF.ae_nonnegative,h] with x hx0 hx
    intro ticket hcell i hi
    exact accepted_rounds x hx0 hx ticket hcell i hi

end Stochastic.ExponentialQuantile
