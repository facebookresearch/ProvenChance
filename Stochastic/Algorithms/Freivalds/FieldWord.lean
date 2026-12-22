-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Randomness.Seed64
public import Mathlib.Data.ZMod.Basic
public import Stochastic.Randomness.WordCircuit
@[expose] public section

namespace Stochastic.Freivalds.FieldWord

abbrev Field := ZMod Seed64.prime

def encode (x : Field) : UInt64 := UInt64.ofNat x.val

theorem val_bound (x : Field) : x.val < 4294967291 :=
  ZMod.val_lt x

theorem encode_toNat (x : Field) : (encode x).toNat = x.val := by
  change x.val % UInt64.size = x.val
  apply Nat.mod_eq_of_lt
  have bound := val_bound x
  change x.val < 18446744073709551616
  omega

theorem encode_injective : Function.Injective encode := by
  intro x y eq
  apply ZMod.val_injective
  simpa only [encode_toNat] using congrArg UInt64.toNat eq

theorem encode_zero : encode 0 = 0 := by simp [encode]

theorem prime_toNat : (UInt64.ofNat Seed64.prime).toNat = Seed64.prime := rfl

theorem encode_add (x y : Field) :
    (encode x + encode y) % UInt64.ofNat Seed64.prime = encode (x + y) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_mod, UInt64.toNat_add, encode_toNat, prime_toNat]
  have bx := val_bound x
  have boundY := val_bound y
  rw [Nat.mod_eq_of_lt (show x.val + y.val < UInt64.size by
    change x.val + y.val < 18446744073709551616; omega)]
  exact (ZMod.val_add x y).symm

theorem encode_mul (x y : Field) :
    (encode x * encode y) % UInt64.ofNat Seed64.prime = encode (x * y) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_mod, UInt64.toNat_mul, encode_toNat, prime_toNat]
  have bx := val_bound x
  have boundY := val_bound y
  have product : x.val * y.val < 18446744073709551616 := by nlinarith
  rw [Nat.mod_eq_of_lt product]
  exact (ZMod.val_mul x y).symm

theorem encode_nat (a : Nat) :
    UInt64.ofNat (a % Seed64.prime) = encode (a : Field) := by
  simp only [encode, ZMod.val_natCast]

end Stochastic.Freivalds.FieldWord
