-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BinaryFieldIrreducible
public import Mathlib.Data.BitVec
public import Batteries.Data.BitVec.Lemmas
public import Init.Data.UInt.Lemmas

@[expose] public section

namespace Stochastic.BinaryField

open Module
open scoped BigOperators

abbrev Word := BitVec 32

def bitEquiv : Bool ≃ ZMod 2 where
  toFun b := (b.toNat : ZMod 2)
  invFun x := decide (x.val = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> rfl

@[simp] theorem bitEquiv_false : bitEquiv false = 0 := rfl
@[simp] theorem bitEquiv_true : bitEquiv true = 1 := rfl

theorem bitEquiv_xor (a b : Bool) : bitEquiv (a ^^ b) = bitEquiv a + bitEquiv b := by
  cases a <;> cases b <;> decide

noncomputable def basis32 : Basis (Fin 32) (ZMod 2) Element :=
  powerBasis.basis.reindex (finCongr powerBasis_dim)

theorem basis32_apply (i : Fin 32) : basis32 i = (AdjoinRoot.root modulus)^i.val := by
  rw [basis32, Basis.reindex_apply, powerBasis.basis_eq_pow]
  rfl

def coefficients (w : Word) (i : Fin 32) : ZMod 2 := bitEquiv (w.getLsbD i.val)

noncomputable def encode (w : Word) : Element := basis32.equivFun.symm (coefficients w)

noncomputable def decode (x : Element) : Word :=
  BitVec.ofFnLE (fun i => bitEquiv.symm (basis32.equivFun x i))

theorem decode_encode (w : Word) : decode (encode w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [decode, encode, LinearEquiv.apply_symm_apply, BitVec.getLsbD_ofFnLE, hi,
    ↓reduceDIte, coefficients, Equiv.symm_apply_apply]

theorem encode_decode (x : Element) : encode (decode x) = x := by
  apply basis32.equivFun.injective
  simp only [encode, LinearEquiv.apply_symm_apply]
  funext i
  simp only [coefficients, decode, BitVec.getLsbD_ofFnLE, i.isLt, ↓reduceDIte,
    Equiv.apply_symm_apply]

noncomputable def wordEquiv : Word ≃ Element where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

theorem element_card : Nat.card Element = 2^32 := by
  rw [← Nat.card_congr wordEquiv,
    Nat.card_congr (BitVec.equivFin.toEquiv : Word ≃ Fin (2^32)), Nat.card_fin]

theorem encode_xor (a b : Word) : encode (a ^^^ b) = encode a + encode b := by
  have h : coefficients (a ^^^ b) = coefficients a + coefficients b := by
    funext i
    simp only [coefficients, BitVec.getLsbD_xor, Pi.add_apply]
    exact bitEquiv_xor _ _
  simp only [encode, h, map_add]

@[simp] theorem encode_zero : encode (0#32) = 0 := by
  have h : coefficients (0#32) = 0 := by
    funext i
    simp only [coefficients, BitVec.getLsbD_zero, bitEquiv_false, Pi.zero_apply]
  simp only [encode, h, map_zero]

theorem encode_sum (w : Word) : encode w =
    ∑ i : Fin 32, if w.getLsbD i.val then (AdjoinRoot.root modulus)^i.val else 0 := by
  rw [encode, Basis.equivFun_symm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [basis32_apply]
  cases h : w.getLsbD i.val <;>
    simp only [coefficients, h, bitEquiv_false, bitEquiv_true, Bool.false_eq_true,
      ↓reduceIte, zero_smul, one_smul]

def taps : Word := 0x00400007#32

/-- Multiplication by the residue of X: carry the top bit into the
irreducible modulus's four lower taps. -/
def xtime (w : Word) : Word :=
  if w.getLsbD 31 then (w <<< 1) ^^^ taps else w <<< 1

end Stochastic.BinaryField
