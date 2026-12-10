-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.Config
@[expose] public section

namespace Stochastic.ExponentialQuantile
open PartialCDFSearch

noncomputable def cut (i : Nat) : ℝ :=
  if i=0 then 0 else if cells ≤ i then 1
  else ExponentialCDF.actual (Numeric.IEEESigned.midpoint i)

theorem cut_monotone : Monotone cut := by
  intro i j hij
  unfold cut
  split_ifs with hi hc hj hjc
  all_goals try omega
  all_goals try norm_num
  all_goals try exact ExponentialCDF.actual_nonnegative _
  all_goals try exact (ExponentialCDF.actual_lt_one _).le
  exact ExponentialCDF.actual_monotone
    (by exact_mod_cast Numeric.IEEESigned.midpoint_monotone hij)

noncomputable def partition : Partition cells where
  positive := Numeric.IEEESigned.cells_positive
  cut := cut
  monotone := cut_monotone
  first := by simp [cut]
  last := by
    have hn : cells ≠ 0 := Nat.ne_of_gt Numeric.IEEESigned.cells_positive
    simp only [cut,hn,↓reduceIte,le_refl]

theorem bounds_sound (i : Nat) :
    ((bounds i).lower : ℝ) ≤ partition.cut i ∧
      partition.cut i ≤ ((bounds i).upper : ℝ) := by
  dsimp only [partition]
  unfold bounds cut
  split_ifs <;> try norm_num
  exact ExponentialFullBounds.bounds_sound _

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
theorem first_internal_lower : (bounds 1).lower = 0 := by with_unfolding_all decide

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
theorem last_internal_upper : (bounds (cells-1)).upper = 1 := by with_unfolding_all decide

theorem ticketOutput_enclosure (ticket : Fin (2^256)) (i : Fin cells)
    (hi : BoundedIEEESampler.ticketOutput config ticket = some i) :
    (bounds i.val).upper ≤ (ticket.val : ℚ)/2^256 ∧
      ((ticket.val : ℚ)+1)/2^256 ≤ (bounds (i.val+1)).lower := by
  have hraw := gated_output_sound cells 64 Numeric.IEEESigned.cells_positive bounds
    ExponentialEnclosure.tailBudget ticket i hi
  dsimp only [output] at hraw
  split_ifs at hraw with h
  · have he := Option.some.inj hraw
    with_unfolding_all simpa only [he,Nat.cast_pow,Nat.cast_ofNat] using h

theorem accepted_interior (ticket : Fin (2^256)) (i : Fin cells)
    (hi : BoundedIEEESampler.ticketOutput config ticket = some i) :
    0 < i.val ∧ i.val+1 < cells := by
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

end Stochastic.ExponentialQuantile
