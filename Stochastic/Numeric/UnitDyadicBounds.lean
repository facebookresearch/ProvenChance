-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Exponential.CDF
@[expose] public section

namespace Stochastic.UnitDyadicBounds

def clamp (q : ℚ) : ℚ := max 0 (min 1 q)

theorem clamp_nonnegative (q : ℚ) : 0 ≤ clamp q := le_max_left _ _

theorem clamp_le_one (q : ℚ) : clamp q ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem clamp_monotone : Monotone clamp := by
  intro a b hab
  exact max_le_max_left 0 (min_le_min_left 1 hab)

theorem clamp_width (a b : ℚ) (hab : a ≤ b) : clamp b-clamp a ≤ b-a := by
  simp only [clamp,max_def,min_def]
  split_ifs <;> linarith

theorem clamp_lower {q : ℚ} {x : ℝ} (h0 : 0 ≤ x) (hqx : (q : ℝ) ≤ x) :
    (clamp q : ℝ) ≤ x := by
  simp only [clamp,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one]
  exact max_le h0 ((min_le_right _ _).trans hqx)

theorem clamp_upper {q : ℚ} {x : ℝ} (h1 : x ≤ 1) (hxq : x ≤ (q : ℝ)) :
    x ≤ (clamp q : ℝ) := by
  simp only [clamp,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one]
  exact (le_min h1 hxq).trans (le_max_right _ _)

def down (bits : Nat) (q : ℚ) : ℚ := (Int.floor (q*2^bits) : ℚ)/2^bits
def up (bits : Nat) (q : ℚ) : ℚ := (Int.ceil (q*2^bits) : ℚ)/2^bits

theorem down_le (bits : Nat) (q : ℚ) : down bits q ≤ q := by
  unfold down
  exact (div_le_iff₀ (by positivity : (0 : ℚ) < 2^bits)).mpr (Int.floor_le _)

theorem le_up (bits : Nat) (q : ℚ) : q ≤ up bits q := by
  unfold up
  exact (le_div_iff₀ (by positivity : (0 : ℚ) < 2^bits)).mpr (Int.le_ceil _)

theorem down_error (bits : Nat) (q : ℚ) : q-1/2^bits ≤ down bits q := by
  unfold down
  apply (le_div_iff₀ (by positivity : (0 : ℚ) < 2^bits)).mpr
  have h := (Int.lt_floor_add_one (q*2^bits)).le
  have he : (q-1/2^bits)*(2 : ℚ)^bits = q*2^bits-1 := by
    field_simp
  rw [he]
  linarith

theorem up_error (bits : Nat) (q : ℚ) : up bits q ≤ q+1/2^bits := by
  unfold up
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2^bits)).mpr
  have h := (Int.ceil_lt_add_one (q*2^bits)).le
  have he : (q+1/2^bits)*(2 : ℚ)^bits = q*2^bits+1 := by
    field_simp
  rw [he]
  exact h

structure Bounds where
  lower : ℚ
  upper : ℚ
  lower_nonnegative : 0 ≤ lower
  lower_le_upper : lower ≤ upper
  upper_le_one : upper ≤ 1

def clipped (lo hi : ℚ) (h : lo ≤ hi) : Bounds where
  lower := clamp lo
  upper := clamp hi
  lower_nonnegative := clamp_nonnegative _
  lower_le_upper := clamp_monotone h
  upper_le_one := clamp_le_one _

def Bounds.Contains (b : Bounds) (x : ℝ) : Prop :=
  (b.lower : ℝ) ≤ x ∧ x ≤ (b.upper : ℝ)

theorem clipped_contains (lo hi : ℚ) (h : lo ≤ hi) (x : ℝ)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    (clipped lo hi h).Contains x :=
  ⟨clamp_lower h0 hlo,clamp_upper h1 hhi⟩

def square (bits : Nat) (b : Bounds) : Bounds :=
  clipped (down bits (b.lower^2)) (up bits (b.upper^2))
    ((down_le _ _).trans ((pow_le_pow_left₀ b.lower_nonnegative b.lower_le_upper 2).trans
      (le_up _ _)))

theorem square_contains (bits : Nat) (b : Bounds) (x : ℝ) (h : b.Contains x) :
    (square bits b).Contains (x^2) := by
  have hl : 0 ≤ (b.lower : ℝ) := by exact_mod_cast b.lower_nonnegative
  have hu : (b.upper : ℝ) ≤ 1 := by exact_mod_cast b.upper_le_one
  have hx : 0 ≤ x := hl.trans h.1
  have hx1 : x ≤ 1 := h.2.trans hu
  have hd : (down bits (b.lower^2) : ℝ) ≤ (b.lower : ℝ)^2 := by
    have hc := Rat.cast_le (K := ℝ).mpr (down_le bits (b.lower^2))
    simpa only [Rat.cast_pow] using hc
  have hu' : (b.upper : ℝ)^2 ≤ (up bits (b.upper^2) : ℝ) := by
    have hc := Rat.cast_le (K := ℝ).mpr (le_up bits (b.upper^2))
    simpa only [Rat.cast_pow] using hc
  have hxSquare : x^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hx hx1 2
  exact clipped_contains _ _ _ _ (sq_nonneg x) hxSquare
    (hd.trans (pow_le_pow_left₀ hl h.1 2))
    ((pow_le_pow_left₀ hx h.2 2).trans hu')

theorem square_width (bits : Nat) (b : Bounds) :
    (square bits b).upper-(square bits b).lower ≤
      2*(b.upper-b.lower)+2/2^bits := by
  have hclip := clamp_width (down bits (b.lower^2)) (up bits (b.upper^2))
    ((down_le _ _).trans ((pow_le_pow_left₀ b.lower_nonnegative b.lower_le_upper 2).trans
      (le_up _ _)))
  have hd := down_error bits (b.lower^2)
  have hu := up_error bits (b.upper^2)
  have hproduct : 0 ≤ (b.upper-b.lower)*(2-b.upper-b.lower) :=
    mul_nonneg (sub_nonneg.mpr b.lower_le_upper) (by linarith [b.upper_le_one,b.lower_le_upper])
  change clamp (up bits (b.upper^2))-clamp (down bits (b.lower^2)) ≤ _
  have hdelta : b.upper^2-b.lower^2 ≤ 2*(b.upper-b.lower) := by
    nlinarith only [hproduct]
  have he : (2 : ℚ)/2^bits = 1/2^bits+1/2^bits := by ring
  have hwidth : up bits (b.upper^2)-down bits (b.lower^2) ≤
      b.upper^2-b.lower^2+2/2^bits := by
    rw [he]
    linarith only [hd,hu]
  exact hclip.trans (hwidth.trans (by linarith only [hdelta]))

def repeatSquare (bits : Nat) (b : Bounds) : Nat → Bounds
  | 0 => b
  | n+1 => square bits (repeatSquare bits b n)

theorem repeatSquare_contains (bits : Nat) (b : Bounds) (x : ℝ) (h : b.Contains x)
    (n : Nat) : (repeatSquare bits b n).Contains (x^(2^n)) := by
  induction n with
  | zero => simpa only [repeatSquare,pow_zero,pow_one] using h
  | succ n ih =>
    have hs := square_contains bits (repeatSquare bits b n) (x^(2^n)) ih
    simpa only [repeatSquare,pow_succ,pow_mul] using hs

theorem repeatSquare_width (bits : Nat) (b : Bounds) (n : Nat) :
    (repeatSquare bits b n).upper-(repeatSquare bits b n).lower ≤
      (2 : ℚ)^n*(b.upper-b.lower)+2*(2^n-1)/2^bits := by
  induction n with
  | zero => simp only [repeatSquare,pow_zero,one_mul,sub_self,mul_zero,zero_div,add_zero,le_refl]
  | succ n ih =>
    calc
      (repeatSquare bits b (n+1)).upper-(repeatSquare bits b (n+1)).lower ≤
          2*((repeatSquare bits b n).upper-(repeatSquare bits b n).lower)+2/2^bits :=
        square_width bits (repeatSquare bits b n)
      _ ≤ 2*((2 : ℚ)^n*(b.upper-b.lower)+2*(2^n-1)/2^bits)+2/2^bits := by gcongr
      _ = (2 : ℚ)^(n+1)*(b.upper-b.lower)+2*(2^(n+1)-1)/2^bits := by
        rw [pow_succ]
        ring

end Stochastic.UnitDyadicBounds
