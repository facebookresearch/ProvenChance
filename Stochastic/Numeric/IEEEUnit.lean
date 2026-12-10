-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.IEEE
public import FloatLib.Floats.Formats.BinaryInterchange.Model.Fields.Proof
import all Mathlib.Algebra.Ring.Rat
import all Mathlib.Data.Rat.Defs
import all Mathlib.Algebra.Field.Rat

@[expose] public section

/-! The ordered positive binary64 encodings from +0 through 1. Their values
are integer multiples of the smallest subnormal. The native adapter goes
through the checked interchange-word bridge, and its rational observation
is proved to be the value used by the sampling cells. -/

namespace Stochastic.Numeric.IEEEUnit

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

def significands : Nat := 2^52
def oneCode : Nat := 1023*significands
abbrev Code := Fin (oneCode+1)

def fields (exponent fraction : Nat) : Model FloatFormat.binary64 :=
  Model.ofFields FloatFormat.binary64 false exponent fraction

def nativeFields (exponent fraction : Nat) : Float :=
  Float.ofModel (Model.toFloatModel (fields exponent fraction))

def fieldValue (exponent fraction : Nat) : ℚ :=
  if exponent = 0 then (fraction : ℚ)/2^(1074 : Nat)
  else ((significands+fraction : Nat) : ℚ)*2^((exponent : Int)-1075)

/-- Reconcile the exported field and native rational power instances. -/
theorem rational_zpow_natCast (x : ℚ) (n : Nat) : x^(n : Int) = x^n := by
  exact Rat.zpow_natCast x n

theorem native_model_decoding (value : Model FloatFormat.binary64) :
    rationalValue (Float.ofModel (Model.toFloatModel value)) = Model.toRat? value := by
  rw [IEEE.rationalValue_eq_model]
  change Model.toRat? (Model.ofFloatModel (Model.toFloatModel value)) = Model.toRat? value
  rw [Model.ofFloatModel_toFloatModel]
  unfold Model.toRat?
  simp only [Model.toDyadic?_ieee_eq_model FloatFormat.binary64 (by decide),
    Model.toModel_canonicalizeModel]

theorem fields_finite (exponent fraction : Nat) (he : exponent ≤ 1023)
    (hf : fraction < significands) : Model.isFinite (fields exponent fraction) = true := by
  unfold fields
  rw [Model.isFinite_ofFields FloatFormat.binary64 false exponent fraction (by change exponent < 2^11; omega) hf]
  change (exponent != 2047) = true
  exact bne_iff_ne.mpr (by omega)

set_option exponentiation.threshold 2048 in
theorem fields_decoding (exponent fraction : Nat) (he : exponent ≤ 1023)
    (hf : fraction < significands) :
    rationalValue (nativeFields exponent fraction) = some (fieldValue exponent fraction) := by
  rw [nativeFields, native_model_decoding]
  unfold Model.toRat?
  rw [show fields exponent fraction = Model.ofFields FloatFormat.binary64 false exponent fraction from rfl,
    Model.toDyadic?_ofFields_of_isFinite FloatFormat.binary64 false exponent fraction
      (by change exponent < 2^11; omega) hf (fields_finite exponent fraction he hf)]
  by_cases he0 : exponent = 0
  · subst exponent
    by_cases hf0 : fraction = 0
    · subst fraction
      simp [fieldValue]
    · simp only [↓reduceIte, hf0, Option.map_some, Dyadic.toRat_mk_false, fieldValue]
      change some ((fraction : ℚ)*2^(-1074 : Int)) = some ((fraction : ℚ)/2^(1074 : Nat))
      apply congrArg some
      with_unfolding_all
        rw [zpow_neg]
        simp only [div_eq_mul_inv]; ring
  · simp only [he0, ↓reduceIte, Option.map_some, Dyadic.toRat_mk_false, fieldValue]
    change some (((2^52+fraction : Nat) : ℚ)*2^((exponent : Int)-1023-52)) =
      some (((2^52+fraction : Nat) : ℚ)*2^((exponent : Int)-1075))
    rw [show (exponent : Int)-1023-52 = (exponent : Int)-1075 by omega]

def ticks (code : Nat) : Nat :=
  let exponent := code/significands
  let fraction := code%significands
  if exponent = 0 then fraction else (significands+fraction)*2^(exponent-1)

def value (code : Code) : ℚ := (ticks code.val : ℚ)/2^(1074 : Nat)

def native (code : Code) : Float := nativeFields (code.val/significands) (code.val%significands)

theorem exponent_bound (code : Code) : code.val/significands ≤ 1023 := by
  have h := code.isLt
  change code.val < 1023*4503599627370496+1 at h
  change code.val/4503599627370496 ≤ 1023
  omega

theorem fraction_bound (code : Code) : code.val%significands < significands :=
  Nat.mod_lt _ (by decide)

set_option exponentiation.threshold 2048 in
theorem fieldValue_ticks (exponent fraction : Nat) :
    fieldValue exponent fraction =
      ((if exponent = 0 then fraction else (significands+fraction)*2^(exponent-1) : Nat) : ℚ)/2^(1074 : Nat) := by
  by_cases he0 : exponent = 0
  · simp only [fieldValue, he0, ↓reduceIte]
  · have hp : 1 ≤ exponent := by omega
    have hex : (exponent : Int)-1075 = ((exponent-1 : Nat) : Int)-(1074 : Int) := by omega
    with_unfolding_all
      simp only [fieldValue, he0, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
      rw [hex, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
      simp only [rational_zpow_natCast, Nat.cast_ofNat, div_eq_mul_inv, mul_assoc]; ring

theorem decoding (code : Code) : rationalValue (native code) = some (value code) := by
  rw [native, fields_decoding _ _ (exponent_bound code) (fraction_bound code),
    fieldValue_ticks]
  rfl

theorem finite (code : Code) : (native code).isFinite = true := IEEE.finite_of_decode (decoding code)

theorem observed (code : Code) : IEEE.observed (native code) = value code := by
  rw [IEEE.observed, decoding]
  rfl

theorem real_value (code : Code) : IEEE.real (native code) = (value code : ℝ) :=
  IEEE.real_of_decode (decoding code)

end Stochastic.Numeric.IEEEUnit
