-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.IEEEPositive.Core
public import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedProof

@[expose] public section

set_option exponentiation.threshold 2048

/-! The binary64 unit encodings lie on FloatLib's canonical IEEE grid. A
positive real in one of the sampler's adjacent-code cells has exactly the
canonical exponent of that cell, including the subnormal and binade edges.
-/

namespace Stochastic.Numeric.IEEEPositive

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

abbrev ticks_succ := IEEEUnit.ticks_succ
abbrev significands_positive := IEEEUnit.significands_positive

def gridMantissa (code : Nat) : Nat :=
  if code/significands = 0 then code%significands else significands+code%significands

def gridExponent (code : Nat) : Int := ((code/significands-1 : Nat) : Int)-1074

noncomputable def gridUnit (code : Nat) : ℝ := bpow binaryRadix (gridExponent code)

noncomputable def nextValue (code : Code) : ℝ := (ticks (code.val+1) : ℝ)/(2^1074 : ℝ)

theorem gridUnit_positive (code : Nat) : 0 < gridUnit code := bpow.pos _ _

theorem ticks_mantissa (code : Nat) : ticks code = gridMantissa code*2^(code/significands-1) := by
  with_unfolding_all
    by_cases he : code/significands = 0 <;> simp [ticks,IEEEUnit.ticks,gridMantissa,he]

theorem gridUnit_formula (code : Nat) :
    gridUnit code = (((2^(code/significands-1) : Nat) : ℝ))/(2^1074 : ℝ) := by
  rw [gridUnit,gridExponent,bpow_binaryRadix,zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [zpow_natCast,Nat.cast_pow,Nat.cast_ofNat,zpow_ofNat]

theorem grid_value (code : Code) : (value code : ℝ) = (gridMantissa code.val : ℝ)*gridUnit code.val := by
  rw [value,Rat.cast_div]
  push_cast
  rw [ticks_mantissa]
  push_cast
  rw [gridUnit_formula]
  push_cast
  ring

theorem grid_next (code : Code) : nextValue code = ((gridMantissa code.val : ℝ)+1)*gridUnit code.val := by
  simp only [nextValue,ticks_succ,ticks_mantissa,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,gridUnit_formula]
  ring

theorem gridMantissa_bounds (code : Nat) :
    gridMantissa code+1 ≤ 2*significands ∧
      (code/significands = 0 → gridMantissa code+1 ≤ significands) ∧
      (code/significands ≠ 0 → significands ≤ gridMantissa code) := by
  with_unfolding_all
    have hm := Nat.mod_lt code significands_positive
    change code % significands < significands at hm
    unfold gridMantissa
    split <;> rename_i he <;> omega

theorem gridExponent_lower (code : Nat) : -1074 ≤ gridExponent code := by
  unfold gridExponent
  omega

/-- Canonical IEEE exponent from the actual sampler cell, rather than an
assumed rounding oracle. It covers every positive subnormal input. -/
theorem cexp_cell (code : Code) (x : ℝ) (hx : 0 < x)
    (hlower : (value code : ℝ) ≤ x) (hupper : x < nextValue code) :
    cexp binaryRadix (Model.fexpOf FloatFormat.binary64) x = gridExponent code.val := by
  with_unfolding_all
    rw [grid_value] at hlower
    rw [grid_next] at hupper
    have hu := (gridUnit_positive code.val).le
    have hm := gridMantissa_bounds code.val
    have h52 : bpow binaryRadix 52 = (significands : ℝ) := by norm_num [bpow_binaryRadix,significands,IEEEUnit.significands]
    have h53 : bpow binaryRadix 53 = (2 : ℝ)*significands := by norm_num [bpow_binaryRadix,significands,IEEEUnit.significands]
    by_cases he : code.val/significands = 0
    · have hexp : gridExponent code.val = -1074 := by simp only [gridExponent,he,Nat.zero_sub,Nat.cast_zero,zero_sub]
      have hsmall : x < bpow binaryRadix (-1022) := by
        have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm.2.1 he)) hu
        have hpow : bpow binaryRadix (-1022) = (significands : ℝ)*gridUnit code.val := by
          rw [show (-1022 : Int) = -1074+52 by norm_num,bpow.add_exp,h52,gridUnit,hexp]
          ring
        rw [hpow]
        exact hupper.trans_le (by simpa only [Nat.cast_add,Nat.cast_one] using hle)
      have hmag := magnitude_le_of_abs_lt_bpow binaryRadix x (-1022) hx.ne'
        (by rwa [abs_of_pos hx])
      rw [hexp]
      change max (magnitude binaryRadix x-53) (-1074) = -1074
      omega
    · have hlow : bpow binaryRadix (gridExponent code.val+52) ≤ x := by
        rw [bpow.add_exp,h52]
        have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm.2.2 he)) hu
        simpa only [gridUnit,mul_comm] using hle.trans hlower
      have hhigh : x < bpow binaryRadix (gridExponent code.val+52+1) := by
        rw [show gridExponent code.val+52+1 = gridExponent code.val+53 by omega,bpow.add_exp,h53]
        have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.1) hu
        have hbound := hupper.trans_le (by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hle)
        simpa only [gridUnit,mul_comm,mul_left_comm,mul_assoc] using hbound
      have hmag := magnitude_eq_of_bpow_bounds binaryRadix x (gridExponent code.val+53)
        (by simpa only [abs_of_pos hx,
          show gridExponent code.val+53-1 = gridExponent code.val+52 by omega] using hlow)
        (by simpa only [abs_of_pos hx,
          show gridExponent code.val+52+1 = gridExponent code.val+53 by omega] using hhigh)
      rw [cexp,hmag]
      change max (gridExponent code.val+53-53) (-1074) = gridExponent code.val
      have hmin := gridExponent_lower code.val
      omega

end Stochastic.Numeric.IEEEPositive
