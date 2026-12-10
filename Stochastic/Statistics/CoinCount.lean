-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Randomness.RademacherFamily

@[expose] public section

/-! Exact count and count-parity expectations for finite fair coin vectors.
These are used for the general k-wise stochastic-rounding counterexample. -/

namespace Stochastic.CoinCount

open scoped BigOperators

def count {k : Nat} (bits : Fin k → Bool) : Nat := ∑ i : Fin k, if bits i then 0 else 1

theorem count_le {k : Nat} (bits : Fin k → Bool) : count bits ≤ k := by
  calc
    count bits ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = k := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one]

theorem count_cons {k : Nat} (bit : Bool) (bits : Fin k → Bool) :
    count (Fin.cons bit bits) = (if bit then 0 else 1)+count bits := by
  simp only [count,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem expect_count (k : Nat) :
    (Program.iid k Program.coin).expect (fun bits => (count bits : ℝ)) = (k : ℝ)/2 := by
  induction k with
  | zero => simp only [Program.iid,Program.expect_pure,count,Fin.sum_univ_zero,Nat.cast_zero,zero_div]
  | succ k ih =>
    rw [Program.iid,Program.expect_bind,Rademacher.coin_expect]
    simp only [Program.expect_map,count_cons,Nat.cast_add,Bool.false_eq_true,
      ↓reduceIte,Nat.cast_zero,Nat.cast_one,Program.expect_add,Program.expect_const,ih,
      Nat.cast_add,Nat.cast_one]
    ring

theorem expect_parity_succ (k : Nat) :
    (Program.iid (k+1) Program.coin).expect (fun bits => ((count bits%2 : Nat) : ℝ)) = (1/2 : ℝ) := by
  rw [Program.iid,Program.expect_bind,Rademacher.coin_expect]
  simp only [Program.expect_map,count_cons,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
  have hp (bits : Fin k → Bool) :
      ((count bits%2 : Nat) : ℝ)+(((1+count bits)%2 : Nat) : ℝ) = 1 := by
    have h : count bits%2+(1+count bits)%2 = 1 := by omega
    exact_mod_cast h
  have hs := congrArg (fun f : (Fin k → Bool) → ℝ => (Program.iid k Program.coin).expect f) (funext hp)
  rw [Program.expect_add,Program.expect_const] at hs
  linarith

theorem expect_parity (k : Nat) (hk : 0 < k) :
    (Program.iid k Program.coin).expect (fun bits => ((count bits%2 : Nat) : ℝ)) = (1/2 : ℝ) := by
  cases k with
  | zero => omega
  | succ k => exact expect_parity_succ k

end Stochastic.CoinCount
