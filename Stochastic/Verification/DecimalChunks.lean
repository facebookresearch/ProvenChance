-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Verification.Decimal
import all Init.Data.Repr
import all Init.Data.String.Basic

@[expose] public section

/-! Chunked certificates for Lean's standard decimal serializer. Splitting
the digit recursion permits large exact probability bounds to be checked
without normalizing a whole long character buffer in one proof. These
theorems concern `Nat.repr`; no alternative serializer is introduced. -/

namespace Stochastic.Verification.Decimal

theorem digits_append (base fuel n : Nat) (left right : List Char) :
    Nat.toDigitsCore base fuel n (left++right) = Nat.toDigitsCore base fuel n left++right := by
  induction fuel generalizing n left with
  | zero => rfl
  | succ fuel ih =>
      rw [digits_step,digits_step]
      split_ifs
      · rfl
      · change Nat.toDigitsCore base fuel (n/base) ((Nat.digitChar (n%base)::left)++right) = _
        exact ih _ _

theorem digits_split (base : Nat) (hbase : 0 < base) (block fuel n : Nat)
    (digits : List Char) (hn : base^block ≤ n) :
    Nat.toDigitsCore base (block+fuel) n digits =
      Nat.toDigitsCore base fuel (n/base^block) (Nat.toDigitsCore base block n digits) := by
  induction block generalizing n digits with
  | zero => simp only [Nat.zero_add,Nat.pow_zero,Nat.div_one,Nat.toDigitsCore]
  | succ block ih =>
      have hq : base^block ≤ n/base := by
        apply (Nat.le_div_iff_mul_le hbase).mpr
        simpa only [Nat.pow_succ] using hn
      have hzero : n/base ≠ 0 := by have hp : 0 < base^block := Nat.pow_pos hbase; omega
      rw [show block+1+fuel = (block+fuel)+1 by omega,digits_step,digits_step]
      simp only [hzero,↓reduceIte]
      rw [ih _ _ hq]
      congr 1
      rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm base]

theorem repr_split (n block k : Nat) (hn : 10^block ≤ n)
    (hupper : n < 10^(block+k+1)) (hqfuel : k+1 ≤ n/10^block+1)
    (hnfuel : block+k+1 ≤ n+1) :
    Nat.repr n = Nat.repr (n/10^block)++String.ofList (Nat.toDigitsCore 10 block n []) := by
  have hq : n/10^block < 10^(k+1) := by
    apply (Nat.div_lt_iff_lt_mul (show 0 < 10^block from Nat.pow_pos (by decide))).mpr
    simpa only [← Nat.pow_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hupper
  rw [repr_bounded n (block+k) hupper hnfuel,
    repr_bounded (n/10^block) k hq hqfuel]
  rw [show block+k+1 = block+(k+1) by omega,digits_split 10 (by decide) block (k+1) n [] hn]
  rw [show Nat.toDigitsCore 10 block n [] = []++Nat.toDigitsCore 10 block n [] by rfl,digits_append]
  exact String.ofList_append

end Stochastic.Verification.Decimal
