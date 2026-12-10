-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Expectation
public import Stochastic.Randomness.EntropyBits

@[expose] public section

/-! Exact weighted Rademacher moments are proved by evaluating the same
finite coin program. These provide the independent reference calculations
for four-wise seeded AMS and higher-moment maximal bounds. -/

namespace Stochastic.Rademacher

open MeasureTheory
open scoped BigOperators

def rationalSign (bit : Bool) : ℚ := if bit then 1 else -1

noncomputable def sign (bit : Bool) : ℝ := if bit then 1 else -1

theorem rationalSign_cast (bit : Bool) : (rationalSign bit : ℝ) = sign bit := by
  cases bit <;> norm_num [rationalSign,sign]

theorem sign_abs (bit : Bool) : |sign bit| = 1 := by
  cases bit <;> norm_num [sign]

theorem coin_expect (f : Bool → ℝ) : Program.coin.expect f = (f true+f false)/2 := by
  simp only [Program.coin, Program.expect_map, Program.expect_uniform, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, BEq.beq, Nat.one_ne_zero, decide_true, decide_false, smul_eq_mul,
    Nat.cast_ofNat]
  ring

theorem expect_average {α : Type*} (p : Program α) (f g : α → ℝ) :
    (p.expect f+p.expect g)/2 = p.expect (fun a => (f a+g a)/2) := by
  calc
    (p.expect f+p.expect g)/2 = (2 : ℝ)⁻¹*p.expect (fun a => f a+g a) := by
      rw [Program.expect_add]
      ring
    _ = p.expect (fun a => (2 : ℝ)⁻¹*(f a+g a)) := (p.expect_mul _ _).symm
    _ = p.expect (fun a => (f a+g a)/2) := by
      congr 1
      funext a
      ring

noncomputable def weightedSum {n : Nat} (weights : Fin n → ℝ) (bits : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, weights i*sign (bits i)

theorem weightedSum_cons {n : Nat} (weights : Fin (n+1) → ℝ) (bit : Bool) (bits : Fin n → Bool) :
    weightedSum weights (Fin.cons bit bits) = weights 0*sign bit+weightedSum (Fin.tail weights) bits := by
  simp only [weightedSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

theorem expect_sum_succ {n : Nat} (weights : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    (Program.iid (n+1) Program.coin).expect (fun bits => f (weightedSum weights bits)) =
      (Program.iid n Program.coin).expect (fun bits =>
        (f (weights 0+weightedSum (Fin.tail weights) bits)+
          f (-weights 0+weightedSum (Fin.tail weights) bits))/2) := by
  rw [Program.iid, Program.expect_bind, coin_expect]
  simp only [Program.expect_map, weightedSum_cons, sign, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg_one]
  exact expect_average _ _ _

theorem mean {n : Nat} (weights : Fin n → ℝ) :
    (Program.iid n Program.coin).expect (weightedSum weights) = 0 := by
  induction n with
  | zero => simp only [Program.iid, Program.expect_pure, weightedSum, Fin.sum_univ_zero]
  | succ n ih =>
      rw [expect_sum_succ weights (fun x : ℝ => x)]
      have he : (fun bits : Fin n → Bool =>
          ((weights 0+weightedSum (Fin.tail weights) bits)+
            (-weights 0+weightedSum (Fin.tail weights) bits))/2) = weightedSum (Fin.tail weights) := by
        funext bits
        ring
      rw [he]
      exact ih (Fin.tail weights)

theorem second_moment {n : Nat} (weights : Fin n → ℝ) :
    (Program.iid n Program.coin).expect (fun bits => weightedSum weights bits^2) =
      ∑ i : Fin n, weights i^2 := by
  induction n with
  | zero => simp only [Program.iid, Program.expect_pure, weightedSum, Fin.sum_univ_zero, zero_pow (by decide : 2 ≠ 0)]
  | succ n ih =>
      rw [expect_sum_succ weights (fun x : ℝ => x^2)]
      have he : (fun bits : Fin n → Bool =>
          ((weights 0+weightedSum (Fin.tail weights) bits)^2+
            (-weights 0+weightedSum (Fin.tail weights) bits)^2)/2) =
          fun bits => weights 0^2+weightedSum (Fin.tail weights) bits^2 := by
        funext bits
        ring
      rw [he, Program.expect_add, Program.expect_const, ih, Fin.sum_univ_succ]
      rfl

theorem fourth_moment {n : Nat} (weights : Fin n → ℝ) :
    (Program.iid n Program.coin).expect (fun bits => weightedSum weights bits^4) =
      3*(∑ i : Fin n, weights i^2)^2-2*∑ i : Fin n, weights i^4 := by
  induction n with
  | zero =>
      simp only [Program.iid, Program.expect_pure, weightedSum, Fin.sum_univ_zero, zero_pow (by decide : 4 ≠ 0)]
      ring
  | succ n ih =>
      rw [expect_sum_succ weights (fun x : ℝ => x^4)]
      have he : (fun bits : Fin n → Bool =>
          ((weights 0+weightedSum (Fin.tail weights) bits)^4+
            (-weights 0+weightedSum (Fin.tail weights) bits)^4)/2) =
          fun bits => weights 0^4+6*weights 0^2*weightedSum (Fin.tail weights) bits^2+
            weightedSum (Fin.tail weights) bits^4 := by
        funext bits
        ring
      rw [he, Program.expect_add, Program.expect_add, Program.expect_const,
        Program.expect_mul, second_moment, ih]
      simp only [Fin.sum_univ_succ, Fin.tail]
      ring

theorem square_variance {n : Nat} (weights : Fin n → ℝ) :
    (Program.iid n Program.coin).expect (fun bits =>
      (weightedSum weights bits^2-(∑ i : Fin n, weights i^2))^2) =
        2*(∑ i : Fin n, weights i^2)^2-2*∑ i : Fin n, weights i^4 := by
  have he : (fun bits => (weightedSum weights bits^2-(∑ i : Fin n, weights i^2))^2) =
      fun bits => weightedSum weights bits^4-
        (2*(∑ i : Fin n, weights i^2))*weightedSum weights bits^2+(∑ i : Fin n, weights i^2)^2 := by
    funext bits
    ring
  rw [he, Program.expect_add, Program.expect_sub, Program.expect_mul, Program.expect_const,
    fourth_moment, second_moment]
  ring

theorem square_variance_le {n : Nat} (weights : Fin n → ℝ) :
    (Program.iid n Program.coin).expect (fun bits =>
      (weightedSum weights bits^2-(∑ i : Fin n, weights i^2))^2) ≤
        2*(∑ i : Fin n, weights i^2)^2 := by
  rw [square_variance]
  have h : 0 ≤ ∑ i : Fin n, weights i^4 := Finset.sum_nonneg (fun i _ => by positivity)
  linarith

end Stochastic.Rademacher
