-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.IEEEUnit

@[expose] public section

/-! The native unit-interval adapter is exactly `Float.ofBits` on the ordered
IEEE word. This proof is independent of numeric conversion or FPU arithmetic. -/

namespace Stochastic.Numeric.IEEEUnit

open FloatLib.Floats.Formats.BinaryInterchange

theorem fields_bits_of_lt (exponent fraction : Nat) (he : exponent < 2^11)
    (hf : fraction < significands) :
    fields exponent fraction = Model.ofNatBits (exponent*significands+fraction) := by
  have hf' : fraction < 2^52 := hf
  have hn : (fields exponent fraction).toNatBits = exponent*significands+fraction := by
    unfold fields
    rw [Model.ofFields_eq_internal]
    change (Model.Internal.mkBits FloatFormat.binary64 false exponent fraction).toNat = _
    unfold Model.Internal.mkBits
    rw [BitVec.toNat_ofNatLT]
    change (0 ||| ((exponent &&& 2^11-1) <<< 52)) ||| (fraction &&& 2^52-1) =
      exponent*significands+fraction
    rw [Nat.zero_or, Nat.and_two_pow_sub_one_of_lt_two_pow he,
      Nat.and_two_pow_sub_one_of_lt_two_pow hf', ← Nat.shiftLeft_add_eq_or_of_lt hf',
      Nat.shiftLeft_eq]
    rfl
  rw [← hn, Model.ofNatBits_toNatBits]

theorem fields_bits (exponent fraction : Nat) (he : exponent ≤ 1023)
    (hf : fraction < significands) :
    fields exponent fraction = Model.ofNatBits (exponent*significands+fraction) :=
  fields_bits_of_lt exponent fraction (by change exponent < 2048; omega) hf

theorem fields_of_code (code : Code) :
    fields (code.val/significands) (code.val%significands) = Model.ofNatBits code.val := by
  rw [fields_bits _ _ (exponent_bound code) (fraction_bound code)]
  congr 1
  rw [Nat.add_comm, Nat.mul_comm]
  exact Nat.mod_add_div _ _

theorem native_eq_ofBits (code : Code) : native code = Float.ofBits (UInt64.ofNat code.val) := by
  unfold native nativeFields
  rw [fields_of_code]
  rfl

/-- Finite unit-interval fields have no NaN payload to canonicalize. -/
theorem fields_canonical_finite (exponent fraction : Nat) (he : exponent < 2047) :
    Model.IsModelCanonical (fields exponent fraction) := by
  constructor
  intro hExp _
  have hNat := congrArg BitVec.toNat hExp
  rw [Model.unpackExponent_toNat, fields, Model.expField_ofFields_of_lt
    FloatFormat.binary64 false exponent fraction (by change exponent < 2^11; omega)] at hNat
  change exponent = 2047 at hNat
  omega

theorem fields_canonical (exponent fraction : Nat) (he : exponent ≤ 1023) :
    Model.IsModelCanonical (fields exponent fraction) :=
  fields_canonical_finite exponent fraction (by omega)

/-- Every finite positive binary64 field word is preserved by the native
adapter, including values larger than one and all subnormals. -/
theorem nativeFields_bits (exponent fraction : Nat) (he : exponent < 2047)
    (hf : fraction < significands) :
    (nativeFields exponent fraction).toBits = UInt64.ofNat (exponent*significands+fraction) := by
  have hround := Model.canonicalizeModel_eq_self _ (fields_canonical_finite exponent fraction he)
  have h := congrArg Model.toNatBits hround
  change (nativeFields exponent fraction).toBits.toNat = (fields exponent fraction).toNatBits at h
  rw [fields_bits_of_lt _ _ (by change exponent < 2048; omega) hf] at h
  apply UInt64.toNat_inj.mp
  have hb : exponent*significands+fraction < 2^64 := by
    change fraction < 4503599627370496 at hf
    change exponent*4503599627370496+fraction < 18446744073709551616
    omega
  rw [Model.toNatBits_ofNatBits_of_lt (fmt := FloatFormat.binary64)
    (exponent*significands+fraction) hb] at h
  exact h.trans (UInt64.toNat_ofNat_of_lt hb).symm

theorem native_bits (code : Code) : (native code).toBits = UInt64.ofNat code.val := by
  have hcanonical := fields_canonical (code.val/significands) (code.val%significands)
    (exponent_bound code)
  have hround := Model.canonicalizeModel_eq_self _ hcanonical
  have h := congrArg Model.toNatBits hround
  change (native code).toBits.toNat =
    (fields (code.val/significands) (code.val%significands)).toNatBits at h
  rw [fields_of_code] at h
  apply UInt64.toNat_inj.mp
  have hb : code.val < 2^64 := by
    have hc := code.isLt
    change code.val < 4607182418800017408+1 at hc
    omega
  rw [Model.toNatBits_ofNatBits_of_lt (fmt := FloatLib.Floats.Formats.BinaryInterchange.FloatFormat.binary64)
    code.val hb] at h
  exact h.trans (UInt64.toNat_ofNat_of_lt hb).symm

end Stochastic.Numeric.IEEEUnit
