-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.IEEEUnitEncoding
public import Stochastic.Numeric.IEEEUnitLocated
public import Stochastic.Sampling.IEEEFloatLib
@[expose] public section
namespace Stochastic.Numeric.IEEEPositive
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
abbrev significands := IEEEUnit.significands
def fields (exponent fraction : Nat) : Model FloatFormat.binary64 :=
  Model.ofFields FloatFormat.binary64 false exponent fraction
def nativeFields (exponent fraction : Nat) : Float :=
  Float.ofModel (Model.toFloatModel (fields exponent fraction))
def fieldValue (exponent fraction : Nat) : ℚ := IEEEUnit.fieldValue exponent fraction
abbrev ticks := IEEEUnit.ticks
abbrev fieldValue_ticks := IEEEUnit.fieldValue_ticks
abbrev native_model_decoding := IEEEUnit.native_model_decoding

def lastCode : Nat := 2047*significands-1
abbrev Code := Fin (lastCode+1)
def value (code : Code) : ℚ := (ticks code.val : ℚ)/2^(1074 : Nat)
def native (code : Code) : Float := nativeFields (code.val/significands) (code.val%significands)

theorem exponent_bound (code : Code) : code.val/significands < 2047 := by
  have h := code.isLt
  change code.val < 9218868437227405311+1 at h
  change code.val/4503599627370496 < 2047
  omega

theorem fraction_bound (code : Code) : code.val%significands < significands :=
  Nat.mod_lt _ (by decide)
theorem fields_finite (exponent fraction : Nat) (he : exponent < 2047)
    (hf : fraction < significands) : Model.isFinite (fields exponent fraction) = true := by
  unfold fields
  rw [Model.isFinite_ofFields FloatFormat.binary64 false exponent fraction (by change exponent < 2^11; omega) hf]
  change (exponent != 2047) = true
  exact bne_iff_ne.mpr (by omega)

set_option exponentiation.threshold 2048 in
theorem fields_decoding (exponent fraction : Nat) (he : exponent < 2047)
    (hf : fraction < significands) :
    rationalValue (nativeFields exponent fraction) = some (fieldValue exponent fraction) := by
  with_unfolding_all
    rw [nativeFields, native_model_decoding]
    unfold Model.toRat?
    rw [show fields exponent fraction = Model.ofFields FloatFormat.binary64 false exponent fraction from rfl,
      Model.toDyadic?_ofFields_of_isFinite FloatFormat.binary64 false exponent fraction
        (by change exponent < 2^11; omega) hf (fields_finite exponent fraction he hf)]
    by_cases he0 : exponent = 0
    · subst exponent
      by_cases hf0 : fraction = 0
      · subst fraction
        simp [fieldValue, IEEEUnit.fieldValue]
      · simp only [↓reduceIte, hf0, Option.map_some, Dyadic.toRat_mk_false, fieldValue, IEEEUnit.fieldValue]
        change some ((fraction : ℚ)*2^(-1074 : Int)) = some ((fraction : ℚ)/2^(1074 : Nat))
        apply congrArg some
        with_unfolding_all
          rw [zpow_neg]
          simp only [div_eq_mul_inv]; ring
    · simp only [he0, ↓reduceIte, Option.map_some, Dyadic.toRat_mk_false, fieldValue, IEEEUnit.fieldValue]
      change some (((2^52+fraction : Nat) : ℚ)*2^((exponent : Int)-1023-52)) =
        some (((2^52+fraction : Nat) : ℚ)*2^((exponent : Int)-1075))
      rw [show (exponent : Int)-1023-52 = (exponent : Int)-1075 by omega]

theorem decoding (code : Code) : rationalValue (native code) = some (value code) := by
  rw [native, fields_decoding _ _ (exponent_bound code) (fraction_bound code),fieldValue,
    fieldValue_ticks]
  rfl

theorem finite (code : Code) : (native code).isFinite = true := IEEE.finite_of_decode (decoding code)

theorem observed (code : Code) : IEEE.observed (native code) = value code := by
  rw [IEEE.observed, decoding]
  rfl

theorem real_value (code : Code) : IEEE.real (native code) = (value code : ℝ) :=
  IEEE.real_of_decode (decoding code)


theorem native_eq_ofBits (code : Code) : native code = Float.ofBits (UInt64.ofNat code.val) := by
  unfold native nativeFields
  change Float.ofModel (Model.toFloatModel (IEEEUnit.fields _ _)) = _
  rw [IEEEUnit.fields_bits_of_lt _ _ (by have h := exponent_bound code; omega) (fraction_bound code)]
  rw [show code.val/significands*significands+code.val%significands=code.val from by
    rw [Nat.mul_comm,Nat.add_comm]; exact Nat.mod_add_div _ _]
  rfl

theorem value_strictMono : StrictMono value := by
  intro left right h
  unfold value
  apply div_lt_div_of_pos_right
  · exact_mod_cast IEEEUnit.ticks_strictMono h
  · positivity

theorem value_nonnegative (code : Code) : 0 ≤ value code := by unfold value; positivity

theorem native_model (code : Code) : IEEE.model (native code) = fields (code.val/significands) (code.val%significands) := by
  change Model.ofFloatModel (Model.toFloatModel (fields _ _)) = _
  rw [Model.ofFloatModel_toFloatModel]
  exact Model.canonicalizeModel_eq_self _
    (IEEEUnit.fields_canonical_finite _ _ (exponent_bound code))

theorem fields_real (code : Code) :
    Model.toReal (fields (code.val/significands) (code.val%significands)) = (value code : ℝ) := by
  rw [← native_model]
  exact real_value code

theorem value_le_max (code : Code) :
    (value code : ℝ) ≤ Model.toReal (Model.posMaxFinite FloatFormat.binary64) := by
  have h := Model.abs_toReal_le_posMaxFinite_of_isFinite _
    (fields_finite _ _ (exponent_bound code) (fraction_bound code))
  rw [fields_real,abs_of_nonneg (by exact_mod_cast value_nonnegative code)] at h
  exact h

end Stochastic.Numeric.IEEEPositive
