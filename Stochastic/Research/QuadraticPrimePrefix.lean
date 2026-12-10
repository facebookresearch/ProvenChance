-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic
@[expose] public section

namespace Stochastic.AffineQuadraticPrimeConstruction
open ZMod

def modulus (N : Nat) : Nat := 8 * N.factorial

theorem reduce_minus_one {p q d : Nat} (divides : d ∣ q)
    (residue : (p : ZMod q) = -1) : (p : ZMod d) = -1 := by
  have reduced := congrArg (ZMod.castHom divides (ZMod d)) residue
  simpa only [map_natCast, map_neg, map_one] using reduced

theorem modulus_eight (N : Nat) : 8 ∣ modulus N := Nat.dvd_mul_right 8 N.factorial

theorem modulus_four (N : Nat) : 4 ∣ modulus N :=
  dvd_trans (by norm_num : 4 ∣ 8) (modulus_eight N)

theorem modulus_factor (N : Nat) {r : Nat} (positive : 0 < r) (bound : r ≤ N) :
    r ∣ modulus N :=
  dvd_trans (Nat.dvd_factorial positive bound) (Nat.dvd_mul_left N.factorial 8)

theorem residue_mod_eight {N p : Nat} (residue : (p : ZMod (modulus N)) = -1) :
    p % 8 = 7 := by
  have reduced := congrArg ZMod.val (reduce_minus_one (modulus_eight N) residue)
  simpa only [ZMod.val_natCast, ZMod.val_neg_one] using reduced

theorem residue_mod_four {N p : Nat} (residue : (p : ZMod (modulus N)) = -1) :
    p % 4 = 3 := by
  have reduced := congrArg ZMod.val (reduce_minus_one (modulus_four N) residue)
  simpa only [ZMod.val_natCast, ZMod.val_neg_one] using reduced

variable {p : Nat} [Fact p.Prime]

theorem small_prime_character_one {N r : Nat} (large : N < p)
    (residue : (p : ZMod (modulus N)) = -1) (prime : r.Prime) (bound : r ≤ N) :
    quadraticChar (ZMod p) (r : ZMod p) = 1 := by
  have p_eight := residue_mod_eight residue
  have p_two : p ≠ 2 := by omega
  have characteristic : ringChar (ZMod p) ≠ 2 := by
    simpa only [ringChar_zmod_n] using p_two
  by_cases r_two : r = 2
  · subst r
    simp only [Nat.cast_ofNat]
    rw [quadraticChar_two characteristic, ZMod.card, χ₈_nat_eq_if_mod_eight]
    have p_odd : p % 2 ≠ 0 := by omega
    simp only [ite_eq_right p_odd, p_eight, or_true, ite_true]
  · let : Fact r.Prime := ⟨prime⟩
    have different : ringChar (ZMod p) ≠ r := by
      rw [ringChar_zmod_n]
      omega
    rw [quadraticChar_odd_prime characteristic r_two different, ZMod.card,
      χ₄_nat_three_mod_four (residue_mod_four residue)]
    have small_residue := reduce_minus_one (modulus_factor N prime.pos bound) residue
    simp only [Int.cast_neg, Int.cast_one, small_residue, neg_one_mul, neg_neg, map_one]

theorem small_character_one {N : Nat} (large : N < p)
    (residue : (p : ZMod (modulus N)) = -1) :
    ∀ n : Nat, 1 ≤ n → n ≤ N → quadraticChar (ZMod p) (n : ZMod p) = 1 := by
  refine Nat.recOnMul (motive := fun n => 1 ≤ n → n ≤ N →
    quadraticChar (ZMod p) (n : ZMod p) = 1) ?_ ?_ ?_ ?_
  · intro positive _
    omega
  · intro _ _
    simp only [Nat.cast_one, map_one]
  · intro r prime _ bound
    exact small_prime_character_one large residue prime bound
  · intro a b ha hb positive bound
    have ab_pos : 0 < a * b := by omega
    have a_pos : 0 < a := Nat.pos_of_ne_zero (by
      intro zero
      rw [zero, zero_mul] at ab_pos
      omega)
    have b_pos : 0 < b := Nat.pos_of_ne_zero (by
      intro zero
      rw [zero, mul_zero] at ab_pos
      omega)
    have a_bound : a ≤ N := (Nat.le_mul_of_pos_right a b_pos).trans bound
    have b_bound : b ≤ N := (Nat.le_mul_of_pos_left b a_pos).trans bound
    rw [Nat.cast_mul, map_mul, ha a_pos a_bound, hb b_pos b_bound, one_mul]

/-- For any finite prefix and any threshold there is a larger odd prime whose
quadratic character equals one throughout the nonzero prefix. The existence
argument uses Mathlib's proved Dirichlet theorem, not a prime-existence axiom. -/
theorem exists_prime_character_prefix (N threshold : Nat) :
    ∃ (p : Nat) (prime : p.Prime), threshold < p ∧ N < p ∧ p % 8 = 7 ∧
      (letI : Fact p.Prime := ⟨prime⟩
       ∀ n : Nat, 1 ≤ n → n ≤ N → quadraticChar (ZMod p) (n : ZMod p) = 1) := by
  have modulus_pos : 0 < modulus N := by unfold modulus; positivity
  let : NeZero (modulus N) := ⟨ne_of_gt modulus_pos⟩
  obtain ⟨p, large, prime, residue⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (q := modulus N) (a := (-1 : ZMod (modulus N))) (by simp) (max N threshold)
  let : Fact p.Prime := ⟨prime⟩
  have N_bound : N < p := (le_max_left N threshold).trans_lt large
  exact ⟨p, prime, (le_max_right N threshold).trans_lt large, N_bound,
    residue_mod_eight residue, small_character_one N_bound residue⟩

end Stochastic.AffineQuadraticPrimeConstruction
