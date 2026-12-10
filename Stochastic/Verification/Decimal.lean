-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.NormNum.GCD
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Rat.Basic

@[expose] public section

namespace Stochastic.Verification.Decimal

theorem digits_step (base fuel n : Nat) (digits : List Char) :
    Nat.toDigitsCore base (fuel+1) n digits =
      if n/base = 0 then Nat.digitChar (n%base)::digits
      else Nat.toDigitsCore base fuel (n/base) (Nat.digitChar (n%base)::digits) := by
  rfl

theorem digits_stable (base : Nat) (hbase : 0 < base) (k : Nat)
    (fuel n : Nat) (digits : List Char) (hn : n < base^(k+1)) (hfuel : k+1 ≤ fuel) :
    Nat.toDigitsCore base fuel n digits = Nat.toDigitsCore base (k+1) n digits := by
  induction k generalizing fuel n digits with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hd : n/base = 0 := Nat.div_eq_of_lt (by simpa only [Nat.zero_add,Nat.pow_one] using hn)
      rw [digits_step,digits_step,hd]
      simp only [↓reduceIte]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [digits_step,digits_step]
      by_cases hd : n/base = 0
      · simp only [hd,↓reduceIte]
      · simp only [hd,↓reduceIte]
        apply ih
        · apply (Nat.div_lt_iff_lt_mul hbase).mpr
          simpa only [Nat.pow_succ] using hn
        · omega

theorem repr_bounded (n k : Nat) (hn : n < 10^(k+1)) (hfuel : k+1 ≤ n+1) :
    Nat.repr n = String.ofList (Nat.toDigitsCore 10 (k+1) n []) := by
  unfold Nat.repr Nat.toDigits
  exact congrArg String.ofList (digits_stable 10 (by decide) k (n+1) n [] hn hfuel)

theorem rational_text (r : Rat) (n : Int) (d : Nat) (hn : r.num = n) (hd : r.den = d)
    (nt dt : String) (hnt : toString n = nt) (hdt : toString d = dt) :
    toString r = if d = 1 then nt else nt++"/"++dt := by
  change (if r.den = 1 then toString r.num else toString r.num++"/"++toString r.den) = _
  rw [hn,hd,hnt,hdt]

end Stochastic.Verification.Decimal
