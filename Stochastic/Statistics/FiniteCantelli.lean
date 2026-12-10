-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Expectation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Cantelli's inequality for the expectation of a finite executable
program. The proof uses the program's branching semantics directly and
does not require an independent sequence or a martingale hypothesis. -/

namespace Stochastic.FiniteCantelli

noncomputable def lowerTail {α : Type*} (X : α → ℝ) (threshold : ℝ) (value : α) : ℝ :=
  if X value ≤ threshold then 1 else 0

theorem shifted_second_moment {α : Type*} (p : Program α) (X : α → ℝ)
    (variance shift : ℝ) (hmean : p.expect X = 0)
    (hsecond : p.expect (fun value => X value^2) = variance) :
    p.expect (fun value => (X value+shift)^2) = variance+shift^2 := by
  have hf : (fun value => (X value+shift)^2) =
      fun value => (X value^2+2*shift*X value)+shift^2 := by
    funext value
    ring
  rw [hf,Program.expect_add,Program.expect_add,Program.expect_mul,hmean,hsecond,Program.expect_const]
  ring

theorem lower_tail {α : Type*} (p : Program α) (X : α → ℝ)
    (threshold variance : ℝ) (hthreshold : 0 < threshold) (hvariance : 0 ≤ variance)
    (hmean : p.expect X = 0) (hsecond : p.expect (fun value => X value^2) = variance) :
    threshold^2/(variance+threshold^2) ≤ p.expect (lowerTail X threshold) := by
  have hpoint (value : α) :
      (threshold+variance/threshold)^2*(1-lowerTail X threshold value) ≤
        (X value+variance/threshold)^2 := by
    unfold lowerTail
    split_ifs with h
    · simp only [sub_self,mul_zero]
      exact sq_nonneg _
    · simp only [sub_zero,mul_one]
      have hx := lt_of_not_ge h
      have hshift : 0 ≤ variance/threshold := by positivity
      nlinarith [sq_nonneg (X value-threshold)]
  have h := p.expect_mono hpoint
  rw [Program.expect_mul,Program.expect_sub,Program.expect_const,
    shifted_second_moment p X variance (variance/threshold) hmean hsecond] at h
  have hfactor : 0 < (threshold+variance/threshold)^2 := by positivity
  have ht : threshold ≠ 0 := ne_of_gt hthreshold
  have hd : variance+threshold^2 ≠ 0 := by positivity
  have hid : (threshold+variance/threshold)^2*(threshold^2/(variance+threshold^2)) =
      (threshold+variance/threshold)^2-(variance+(variance/threshold)^2) := by
    field_simp [ht,hd]
    ring
  apply le_of_mul_le_mul_left (a := (threshold+variance/threshold)^2) _ hfactor
  rw [hid]
  linarith

theorem lower_tail_fourth {α : Type*} (p : Program α) (X : α → ℝ)
    (threshold moment : ℝ) (hthreshold : 0 < threshold)
    (hmoment : p.expect (fun value => X value^4) = moment) :
    1-moment/threshold^4 ≤ p.expect (lowerTail X threshold) := by
  have hpoint (value : α) :
      threshold^4*(1-lowerTail X threshold value) ≤ X value^4 := by
    unfold lowerTail
    split_ifs with h
    · simp only [sub_self,mul_zero]
      positivity
    · simp only [sub_zero,mul_one]
      exact pow_le_pow_left₀ hthreshold.le (le_of_lt (lt_of_not_ge h)) 4
  have h := p.expect_mono hpoint
  rw [Program.expect_mul,Program.expect_sub,Program.expect_const,hmoment] at h
  have ht : 0 < threshold^4 := by positivity
  have hid : threshold^4*(1-moment/threshold^4) = threshold^4-moment := by
    field_simp [ne_of_gt ht]
  apply le_of_mul_le_mul_left (a := threshold^4) _ ht
  rw [hid]
  linarith

end Stochastic.FiniteCantelli
