-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.IEEEUnitLocated
public import Stochastic.Sampling.IEEENearestEven

@[expose] public section

set_option exponentiation.threshold 2048

/-! The sampler's integer-cell decoder and FloatLib's canonical IEEE rounding
choose the same value at every input in `[0,1)`. Midpoints are included and use
the parity of the stored significand; the measure-zero tie argument is not
used for this pointwise result. -/

namespace Stochastic.IEEEUniform

open Numeric.IEEEUnit
open FloatLib.Floats.Formats.BinaryInterchange

def zeroEncoding : Code := ⟨0,Nat.zero_lt_succ _⟩

@[simp] theorem value_zeroEncoding : value zeroEncoding = 0 := by
  simp [value,ticks,zeroEncoding]

noncomputable def nearestBoundary (i : Nat) : ℝ := (nearestCut i : ℝ)/(2^1075 : ℝ)

theorem nextValue_successor (code : Code) (h : code.val < oneCode) :
    nextValue code = (value (successor code h) : ℝ) := by
  simp only [nextValue,value,successor,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
    Rat.cast_ofNat]

theorem cellMidpoint_successor (code : Code) (h : code.val < oneCode) :
    cellMidpoint code = ((value code : ℝ)+value (successor code h))/2 := by
  rw [← nextValue_successor,cellMidpoint,grid_value,grid_next]
  ring

theorem nearestBoundary_lower (code : Code) : nearestBoundary code.val ≤ (value code : ℝ) := by
  by_cases hzero : code.val = 0
  · simp only [nearestBoundary,nearestCut,hzero,↓reduceIte,Nat.cast_zero,zero_div]
    exact_mod_cast value_nonnegative code
  · have hc : code.val ≤ oneCode := by have := code.isLt; omega
    simp only [nearestBoundary,nearestCut,hzero,hc,↓reduceIte]
    change ((ticks (predecessor code).val+ticks code.val : Nat) : ℝ)/(2^1075 : ℝ) ≤ _
    rw [midpoint_ticks]
    have hpred : predecessor code ≤ code := by change code.val-1 ≤ code.val; omega
    have hv : (value (predecessor code) : ℝ) ≤ value code :=
      by exact_mod_cast value_strictMono.monotone hpred
    linarith

theorem nearestBoundary_upper (code : Code) : (value code : ℝ) ≤ nearestBoundary (code.val+1) := by
  by_cases hc : code.val < oneCode
  · have hz : code.val+1 ≠ 0 := by omega
    have hb : code.val+1 ≤ oneCode := by omega
    simp only [nearestBoundary,nearestCut,hz,hb,↓reduceIte,Nat.add_sub_cancel]
    change _ ≤ ((ticks code.val+ticks (successor code hc).val : Nat) : ℝ)/(2^1075 : ℝ)
    rw [midpoint_ticks]
    have hs : code ≤ successor code hc := by change code.val ≤ code.val+1; omega
    have hv : (value code : ℝ) ≤ value (successor code hc) :=
      by exact_mod_cast value_strictMono.monotone hs
    linarith
  · have hz : code.val+1 ≠ 0 := by omega
    have hb : ¬code.val+1 ≤ oneCode := by omega
    simp only [nearestBoundary,nearestCut,hz,hb,↓reduceIte,Nat.cast_pow,Nat.cast_ofNat,
      div_self (by positivity : (2 : ℝ)^1075 ≠ 0)]
    exact_mod_cast value_le_one code

theorem nearestBoundary_successor (code : Code) (h : code.val < oneCode) :
    nearestBoundary (code.val+1) = cellMidpoint code := by
  have hz : code.val+1 ≠ 0 := by omega
  have hb : code.val+1 ≤ oneCode := by omega
  simp only [nearestBoundary,nearestCut,hz,hb,↓reduceIte,Nat.add_sub_cancel]
  change ((ticks code.val+ticks (successor code h).val : Nat) : ℝ)/(2^1075 : ℝ) = _
  rw [midpoint_ticks,cellMidpoint_successor]

theorem boundary_lt_value (code : Code) (h : 0 < code.val) :
    (boundary code : ℝ) < (value code : ℝ) := by
  rw [boundary_midpoint]
  have hp : predecessor code < code := by change code.val-1 < code.val; omega
  have hv : (value (predecessor code) : ℝ) < value code :=
    by exact_mod_cast value_strictMono hp
  linarith

theorem boundary_successor (code : Code) (h : code.val < oneCode) :
    (boundary (successor code h) : ℝ) = cellMidpoint code := by
  rw [boundary_midpoint,cellMidpoint_successor]
  have hp : predecessor (successor code h) = code := by
    apply Fin.ext
    simp only [predecessor,successor,Nat.add_sub_cancel]
  rw [hp]

theorem right_cell_lower (code : Code) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hc : code.val < oneCode) (hlower : (value code : ℝ) ≤ x) (hupper : x < cellMidpoint code) :
    roundNearestRightCode x = code := by
  apply (nearestPartition.ideal_eq_iff x hx code).mpr
  dsimp only [nearestPartition]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  change nearestBoundary code.val ≤ x ∧ x < nearestBoundary (code.val+1)
  exact ⟨(nearestBoundary_lower code).trans hlower,
    (nearestBoundary_successor code hc) ▸ hupper⟩

theorem right_cell_upper (code : Code) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hc : code.val < oneCode) (hlower : cellMidpoint code ≤ x) (hupper : x < nextValue code) :
    roundNearestRightCode x = successor code hc := by
  apply (nearestPartition.ideal_eq_iff x hx (successor code hc)).mpr
  dsimp only [nearestPartition]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  change nearestBoundary (code.val+1) ≤ x ∧ x < nearestBoundary (code.val+1+1)
  constructor
  · rw [nearestBoundary_successor code hc]
    exact hlower
  · have hb := nearestBoundary_upper (successor code hc)
    rw [nextValue_successor code hc] at hupper
    exact hupper.trans_le hb

theorem even_cell_lower (code : Code) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hc : code.val < oneCode) (hlower : (value code : ℝ) ≤ x) (hupper : x < cellMidpoint code) :
    roundNearestEvenCode x = code := by
  have hbad : ¬(0 < code.val ∧ code.val%2 = 1 ∧ x = (boundary code : ℝ)) := by
    intro h
    have hb := boundary_lt_value code h.1
    linarith [h.2.2]
  rw [roundNearestEvenCode,right_cell_lower code x hx hc hlower hupper]
  exact ite_eq_right hbad

theorem even_cell_upper (code : Code) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hc : code.val < oneCode) (hlower : cellMidpoint code < x) (hupper : x < nextValue code) :
    roundNearestEvenCode x = successor code hc := by
  have hbad : ¬(0 < (successor code hc).val ∧ (successor code hc).val%2 = 1 ∧
      x = (boundary (successor code hc) : ℝ)) := by
    intro h
    rw [boundary_successor] at h
    linarith [h.2.2]
  rw [roundNearestEvenCode,right_cell_upper code x hx hc hlower.le hupper]
  exact ite_eq_right hbad

theorem even_cell_tie (code : Code) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hc : code.val < oneCode) (hmid : x = cellMidpoint code) :
    roundNearestEvenCode x = if code.val%2 = 1 then successor code hc else code := by
  rw [roundNearestEvenCode,right_cell_upper code x hx hc hmid.ge
    (hmid ▸ (cellMidpoint_between code).2),boundary_successor]
  have hp : predecessor (successor code hc) = code := by
    apply Fin.ext
    simp only [predecessor,successor,Nat.add_sub_cancel]
  by_cases he : code.val%2 = 1
  · have hs : (successor code hc).val%2 = 0 := by dsimp only [successor]; omega
    simp only [he,hs,Nat.zero_ne_one,and_false,false_and,↓reduceIte]
  · have hs : (successor code hc).val%2 = 1 := by dsimp only [successor]; omega
    have hspos : 0 < (successor code hc).val := by dsimp only [successor]; omega
    simp only [he,hs,hspos,hmid,and_self,↓reduceIte,hp]

theorem gridMantissa_parity (code : Code) : gridMantissa code.val%2 = code.val%2 := by
  have hs : significands%2 = 0 := by decide
  have hm := congrArg (fun n : Nat => n%2) (Nat.mod_add_div code.val significands)
  simp only [Nat.add_mod,Nat.mul_mod,hs,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at hm
  by_cases he : code.val/significands = 0 <;>
    simp only [gridMantissa,he,↓reduceIte,Nat.add_mod,hs,Nat.zero_add,Nat.mod_mod,hm]

theorem roundDown_below_one (x : ℝ) : (roundDownCode x).val < oneCode :=
  (downPartition.ideal x).isLt

theorem roundDown_zero : roundDownCode 0 = zeroEncoding := by
  have hcell := roundDown_cell 0 (show (0 : ℝ) ∈ Set.Ico 0 1 by norm_num)
  have hle : value (roundDownCode 0) ≤ 0 := by exact_mod_cast hcell.1
  have hv := le_antisymm hle (value_nonnegative (roundDownCode 0))
  apply value_strictMono.injective
  rw [hv,value_zeroEncoding]

theorem roundNearestEven_zero : roundNearestEvenCode 0 = zeroEncoding := by
  have hmid : 0 < cellMidpoint zeroEncoding := by
    simpa only [value_zeroEncoding,Rat.cast_zero] using (cellMidpoint_between zeroEncoding).1
  exact even_cell_lower zeroEncoding 0 (by norm_num) (by decide)
    (by simp only [value_zeroEncoding,Rat.cast_zero,le_refl]) hmid

theorem roundAt_down_positive (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) (hpos : 0 < x) :
    Model.roundAt FloatFormat.binary64 x .down = (value (roundDownCode x) : ℝ) := by
  have h := roundDown_cell x hx
  exact roundAt_down_cell _ x hpos h.1 (by simpa only [nextValue,Nat.cast_pow,Nat.cast_ofNat] using h.2)

theorem roundAt_nearest_positive (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) (hpos : 0 < x) :
    Model.roundAt FloatFormat.binary64 x .nearest = (value (roundNearestEvenCode x) : ℝ) := by
  let code := roundDownCode x
  have hc := roundDown_below_one x
  have hcell := roundDown_cell x hx
  have hupper : x < nextValue code := by
    simpa only [nextValue,Nat.cast_pow,Nat.cast_ofNat] using hcell.2
  rcases lt_trichotomy x (cellMidpoint code) with hlt | heq | hgt
  · rw [even_cell_lower code x hx hc hcell.1 hlt]
    exact roundAt_nearest_lower code x hpos hcell.1 hlt
  · rw [even_cell_tie code x hx hc heq]
    have hr := roundAt_nearest_tie code (heq ▸ hpos)
    rw [← heq,gridMantissa_parity] at hr
    rw [hr,nextValue_successor code hc]
    by_cases he : code.val%2 = 1 <;> simp only [he,↓reduceIte]
  · rw [even_cell_upper code x hx hc hgt hupper]
    rw [← nextValue_successor code hc]
    exact roundAt_nearest_upper code x hpos hgt hupper

theorem roundAt_down_unit (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Model.roundAt FloatFormat.binary64 x .down = (value (roundDownCode x) : ℝ) := by
  rcases eq_or_lt_of_le hx.1 with he | hpos
  · rw [← he,roundDown_zero,value_zeroEncoding,Rat.cast_zero,
      Model.roundAt_zero FloatFormat.binary64 .down]
  · exact roundAt_down_positive x hx hpos

theorem roundAt_nearest_unit (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Model.roundAt FloatFormat.binary64 x .nearest = (value (roundNearestEvenCode x) : ℝ) := by
  rcases eq_or_lt_of_le hx.1 with he | hpos
  · rw [← he,roundNearestEven_zero,value_zeroEncoding,Rat.cast_zero,
      Model.roundAt_zero FloatFormat.binary64 .nearest]
  · exact roundAt_nearest_positive x hx hpos

end Stochastic.IEEEUniform
