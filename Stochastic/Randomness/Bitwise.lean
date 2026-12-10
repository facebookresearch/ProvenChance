-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Runtime
public import Init.Data.UInt.Bitwise
public import Init.Data.UInt.Lemmas

@[expose] public section

namespace Stochastic.Bitwise

/-- When three shifts discard the entire word, two correction shifts invert
the xor-shift. The proof is bitwise and does not trust native bit blasting. -/
def xorRight (w s : Nat) (hs : w ≤ 3*s) : BitVec w ≃ BitVec w where
  toFun x := x ^^^ (x >>> s)
  invFun x := x ^^^ (x >>> s) ^^^ (x >>> (2*s))
  left_inv x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
    have ha : s + (s+i) = 2*s+i := by omega
    have hb : s + (2*s+i) = 3*s+i := by omega
    have hz : x.getLsbD (3*s+i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    rw [ha, hb, hz]
    cases x.getLsbD i <;> cases x.getLsbD (s+i) <;> cases x.getLsbD (2*s+i) <;> rfl
  right_inv x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
    have ha : s + (s+i) = 2*s+i := by omega
    have hb : 2*s + (s+i) = 3*s+i := by omega
    have hz : x.getLsbD (3*s+i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    rw [ha, hb, hz]
    cases x.getLsbD i <;> cases x.getLsbD (s+i) <;> cases x.getLsbD (2*s+i) <;> rfl

def multiply (w : Nat) (a b : BitVec w) (hab : a*b = 1#w) : BitVec w ≃ BitVec w where
  toFun x := x*a
  invFun x := x*b
  left_inv x := by
    change x*a*b = x
    rw [BitVec.mul_assoc, hab, BitVec.mul_one]
  right_inv x := by
    change x*b*a = x
    rw [BitVec.mul_assoc, BitVec.mul_comm b a, hab, BitVec.mul_one]

def wordEquiv : UInt64 ≃ BitVec 64 where
  toFun := UInt64.toBitVec
  invFun := UInt64.ofBitVec
  left_inv := UInt64.ofBitVec_toBitVec
  right_inv := UInt64.toBitVec_ofBitVec

end Stochastic.Bitwise
