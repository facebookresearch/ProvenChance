-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Gaussian.Budget
public import Stochastic.Numeric.IEEESigned.Interior
@[expose] public section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
namespace Stochastic.GaussianQuantile
open MeasureTheory ProbabilityTheory PartialCDFSearch Set
open scoped ENNReal NNReal

theorem first_internal_lower : (bounds 1).lower = 0 := by with_unfolding_all decide
theorem last_internal_upper : (bounds (cells-1)).upper = 1 := by with_unfolding_all decide

theorem ticketOutput_enclosure (ticket : Fin (2^256)) (i : Fin cells)
    (hi : ticketOutput ticket = some i) :
    (bounds i.val).upper ≤ (ticket.val : ℚ)/2^256 ∧
      ((ticket.val : ℚ)+1)/2^256 ≤ (bounds (i.val+1)).lower := by
  have hraw := gated_output_sound cells 64 Numeric.IEEESigned.cells_positive bounds
    GaussianEnclosure.tailBudget ticket i hi
  dsimp only [output] at hraw
  split_ifs at hraw with h
  · have he := Option.some.inj hraw
    with_unfolding_all simpa only [he,Nat.cast_pow,Nat.cast_ofNat] using h

theorem accepted_interior (ticket : Fin (2^256)) (i : Fin cells)
    (hi : ticketOutput ticket = some i) : 0 < i.val ∧ i.val+1 < cells := by
  have hb := ticketOutput_enclosure ticket i hi
  have hpos : (0 : ℚ) < ((ticket.val : ℚ)+1)/(2^256 : ℚ) := by positivity
  have hlt : (ticket.val : ℚ)/(2^256 : ℚ) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    exact_mod_cast ticket.isLt
  constructor
  · by_contra hn
    have hz : i.val = 0 := by omega
    rw [hz,zero_add,first_internal_lower] at hb
    exact not_le_of_gt hpos hb.2
  · by_contra hn
    have hh : i.val = cells-1 := by have hh := i.isLt; omega
    rw [hh,last_internal_upper] at hb
    exact not_le_of_gt hlt hb.1

theorem accepted_rounds (x : ℝ) (hx : x ∉ range (fun q : ℚ => (q : ℝ)))
    (ticket : Fin (2^256)) (hcell : GaussianCDF.cdf x ∈ UnitUniform.cell ticket)
    (i : Fin cells) (hi : ticketOutput ticket = some i) :
    Numeric.IEEESigned.native i = IEEEUniform.ieeeRounded .nearest x := by
  have hraw := gated_output_sound cells 64 Numeric.IEEESigned.cells_positive bounds
    GaussianEnclosure.tailBudget ticket i hi
  have hc := output_sound partition 64 bounds bounds_sound ticket (GaussianCDF.cdf x) hcell i hraw
  have hp := accepted_interior ticket i hi
  have hz : i.val ≠ 0 := Nat.ne_of_gt hp.1
  have hc' : ¬cells ≤ i.val := not_le.mpr i.isLt
  have hzs : i.val+1 ≠ 0 := by omega
  have hcs : ¬cells ≤ i.val+1 := not_le.mpr hp.2
  simp only [partition,cut,hz,hc',hzs,hcs,↓reduceIte] at hc
  have hl : (Numeric.IEEESigned.midpoint i.val : ℝ) ≤ x :=
    GaussianCDF.cdf_strictMono.le_iff_le.mp hc.1
  have hne : (Numeric.IEEESigned.midpoint i.val : ℝ) ≠ x :=
    fun he => hx ⟨Numeric.IEEESigned.midpoint i.val,he⟩
  have hu : x < (Numeric.IEEESigned.midpoint (i.val+1) : ℝ) :=
    GaussianCDF.cdf_strictMono.lt_iff_lt.mp hc.2
  exact Numeric.IEEESigned.nearest_interior i x hp.1 (lt_of_le_of_ne hl hne) hu

end Stochastic.GaussianQuantile
