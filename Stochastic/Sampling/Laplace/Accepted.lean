-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Laplace.Partition
public import Stochastic.Sampling.BoundedIEEE.Law
@[expose] public section
set_option exponentiation.threshold 4096

namespace Stochastic.LaplaceQuantile
open MeasureTheory ProbabilityTheory PartialCDFSearch Set

theorem accepted_rounds (x : ℝ) (hx : x ∉ range (fun q : ℚ => (q : ℝ)))
    (ticket : Fin (2^256)) (hcell : LaplaceCDF.cdf x ∈ UnitUniform.cell ticket)
    (i : Fin cells) (hi : BoundedIEEESampler.ticketOutput config ticket = some i) :
    Numeric.IEEESigned.native i = IEEEUniform.ieeeRounded .nearest x := by
  have hraw := gated_output_sound cells 64 Numeric.IEEESigned.cells_positive bounds
    ExponentialEnclosure.tailBudget ticket i hi
  have hc := output_sound partition 64 bounds bounds_sound ticket (LaplaceCDF.cdf x) hcell i hraw
  have hp := accepted_interior ticket i hi
  have hz : i.val ≠ 0 := Nat.ne_of_gt hp.1
  have hc' : ¬cells ≤ i.val := not_le.mpr i.isLt
  have hzs : i.val+1 ≠ 0 := by omega
  have hcs : ¬cells ≤ i.val+1 := not_le.mpr hp.2
  simp only [partition,cut,hz,hc',hzs,hcs,↓reduceIte] at hc
  have hl : (Numeric.IEEESigned.midpoint i.val : ℝ) ≤ x :=
    LaplaceCDF.cdf_strictMono.le_iff_le.mp hc.1
  have hne : (Numeric.IEEESigned.midpoint i.val : ℝ) ≠ x :=
    fun he => hx ⟨Numeric.IEEESigned.midpoint i.val,he⟩
  have hu : x < (Numeric.IEEESigned.midpoint (i.val+1) : ℝ) :=
    LaplaceCDF.cdf_strictMono.lt_iff_lt.mp hc.2
  exact Numeric.IEEESigned.nearest_interior i x hp.1 (lt_of_le_of_ne hl hne) hu

noncomputable def model : BoundedIEEESampler.Model config where
  source := Probability.ofMeasure LaplaceCDF.measure
  cdf := LaplaceCDF.cdf
  cdf_measurable := LaplaceCDF.cdf_measurable
  uniform_law := LaplaceCDF.uniform_law
  accepted_rounds := by
    have h := (countable_range (fun q : ℚ => (q : ℝ))).ae_notMem LaplaceCDF.measure
    filter_upwards [h] with x hx
    intro ticket hcell i hi
    exact accepted_rounds x hx ticket hcell i hi

end Stochastic.LaplaceQuantile
