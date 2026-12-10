-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.BinaryEncoding

@[expose] public section

namespace Stochastic.BinaryField

open Polynomial
open scoped BigOperators

noncomputable def fieldBit (b : Bool) : Element := if b then 1 else 0

@[simp] theorem fieldBit_false : fieldBit false = 0 := rfl
@[simp] theorem fieldBit_true : fieldBit true = 1 := rfl

theorem encode_linear (w : Word) : encode w =
    ∑ i : Fin 32, fieldBit (w.getLsbD i.val) * (AdjoinRoot.root modulus)^i.val := by
  simp only [fieldBit, ite_mul, one_mul, zero_mul]
  exact encode_sum w

theorem root_relation : (AdjoinRoot.root modulus)^32 =
    (AdjoinRoot.root modulus)^22 + (AdjoinRoot.root modulus)^2 + AdjoinRoot.root modulus + 1 := by
  have h := AdjoinRoot.eval₂_root modulus
  change modulus.eval₂ (algebraMap (ZMod 2) Element) (AdjoinRoot.root modulus) = 0 at h
  conv at h => lhs; arg 3; rw [modulus]
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  have h' : (AdjoinRoot.root modulus)^32 +
      ((AdjoinRoot.root modulus)^22 + (AdjoinRoot.root modulus)^2 + AdjoinRoot.root modulus + 1) = 0 := by
    convert h using 1
    ring
  exact (eq_neg_of_add_eq_zero_left h').trans (CharTwo.neg_eq _)

set_option maxHeartbeats 2000000 in
theorem encode_taps : encode taps =
    (AdjoinRoot.root modulus)^22 + (AdjoinRoot.root modulus)^2 + AdjoinRoot.root modulus + 1 := by
  simp only [encode_linear, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num [taps, BitVec.getLsbD_ofNat, fieldBit]
  ring

set_option maxHeartbeats 2000000 in
theorem encode_shift (w : Word) :
    encode (w <<< 1) + fieldBit (w.getLsbD 31)*(AdjoinRoot.root modulus)^32 =
      AdjoinRoot.root modulus * encode w := by
  simp only [encode_linear, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    BitVec.getLsbD_shiftLeft]
  norm_num only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, fieldBit_false]
  simp
  ring

theorem encode_xtime (w : Word) : encode (xtime w) = AdjoinRoot.root modulus * encode w := by
  have h := encode_shift w
  cases hb : w.getLsbD 31 with
  | false =>
      simpa only [xtime, hb, Bool.false_eq_true, ↓reduceIte, fieldBit_false, zero_mul, add_zero] using h
  | true =>
      simp only [hb, fieldBit_true, one_mul, root_relation] at h
      simpa only [xtime, hb, ↓reduceIte, encode_xor, encode_taps] using h

noncomputable def lowPolynomial (n : Nat) (w : Word) : Element :=
  ∑ i : Fin n, fieldBit (w.getLsbD i.val)*(AdjoinRoot.root modulus)^i.val

theorem lowPolynomial_succ (n : Nat) (w : Word) :
    lowPolynomial (n+1) w = fieldBit (w.getLsbD 0) +
      AdjoinRoot.root modulus * lowPolynomial n (w >>> 1) := by
  simp only [lowPolynomial, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ, BitVec.getLsbD_ushiftRight, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm 1 i.val, pow_succ]
  ring

theorem lowPolynomial_32 (w : Word) : lowPolynomial 32 w = encode w := (encode_linear w).symm

/-- Carryless multiplication with a fixed, 32-step forward loop. All
arithmetic performed by this function is on binary words. -/
def mulLoop : Nat → Word → Word → Word → Word
  | 0, _, _, accumulator => accumulator
  | n+1, a, b, accumulator =>
      mulLoop n (xtime a) (b >>> 1) (if b.getLsbD 0 then accumulator ^^^ a else accumulator)

theorem encode_mulLoop (n : Nat) (a b accumulator : Word) :
    encode (mulLoop n a b accumulator) = encode accumulator + encode a*lowPolynomial n b := by
  induction n generalizing a b accumulator with
  | zero => simp only [mulLoop, lowPolynomial, Fin.sum_univ_zero, mul_zero, add_zero]
  | succ n ih =>
      have hs : encode (if b.getLsbD 0 then accumulator ^^^ a else accumulator) =
          encode accumulator + fieldBit (b.getLsbD 0)*encode a := by
        cases b.getLsbD 0 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, encode_xor, fieldBit_false, fieldBit_true,
            zero_mul, one_mul, add_zero]
      rw [mulLoop, ih, hs, encode_xtime, lowPolynomial_succ]
      ring

def multiply (a b : Word) : Word := mulLoop 32 a b (0#32)

theorem encode_multiply (a b : Word) : encode (multiply a b) = encode a * encode b := by
  simp only [multiply, encode_mulLoop, encode_zero, zero_add, lowPolynomial_32]

end Stochastic.BinaryField
