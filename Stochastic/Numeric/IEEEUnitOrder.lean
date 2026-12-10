-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.Numeric.IEEEUnit

@[expose] public section

/-! Successor spacings and order of every nonnegative binary64 value from
zero through one, including the subnormal/normal transition and binades. -/

namespace Stochastic.Numeric.IEEEUnit

theorem significands_positive : 0 < significands := by decide

theorem ticks_zero : ticks 0 = 0 := by simp [ticks]

theorem ticks_one : ticks oneCode = 2^(1074 : Nat) := by
  unfold ticks oneCode
  simp only [Nat.mul_div_cancel 1023 significands_positive, Nat.mul_mod_left,
    show (1023 : Nat) ≠ 0 from by decide, ↓reduceIte, add_zero]
  rw [significands, ← pow_add]

/-- Adjacent binary64 codes have their exact IEEE spacing. The first two
binades both use a one-tick spacing. -/
theorem ticks_succ (code : Nat) :
    ticks (code+1) = ticks code+2^(code/significands-1) := by
  have hm := Nat.mod_lt code significands_positive
  have hspos := significands_positive
  by_cases hlast : code%significands+1 = significands
  · have hd : (code+1)/significands = code/significands+1 := by
      change code%4503599627370496+1 = 4503599627370496 at hlast
      change (code+1)/4503599627370496 = code/4503599627370496+1
      omega
    have hr : (code+1)%significands = 0 := by
      change code%4503599627370496+1 = 4503599627370496 at hlast
      change (code+1)%4503599627370496 = 0
      omega
    have hfrac : code%significands = significands-1 := by omega
    simp only [ticks, hd, hr, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      ↓reduceIte, add_zero, Nat.add_sub_cancel, hfrac]
    by_cases he : code/significands = 0
    · simp only [he, ↓reduceIte, Nat.zero_sub, pow_zero]
      omega
    · rw [ite_eq_right he]
      have hp : code/significands = (code/significands-1)+1 :=
        (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)).symm
      rw [hp, pow_succ]
      simp only [Nat.add_sub_cancel]
      have hs : significands-1+1 = significands := by have := significands_positive; omega
      nlinarith [congrArg (fun n : Nat => n*2^(code/significands-1)) hs]
  · have hd : (code+1)/significands = code/significands := by
      change code%4503599627370496 < 4503599627370496 at hm
      change code%4503599627370496+1 ≠ 4503599627370496 at hlast
      change (code+1)/4503599627370496 = code/4503599627370496
      omega
    have hr : (code+1)%significands = code%significands+1 := by
      change code%4503599627370496 < 4503599627370496 at hm
      change code%4503599627370496+1 ≠ 4503599627370496 at hlast
      change (code+1)%4503599627370496 = code%4503599627370496+1
      omega
    simp only [ticks, hd, hr]
    by_cases he : code/significands = 0
    · simp only [he, ↓reduceIte, Nat.zero_sub, pow_zero]
    · simp only [he, ↓reduceIte]
      ring

theorem ticks_strictMono : StrictMono ticks := by
  apply strictMono_nat_of_lt_succ
  intro code
  rw [ticks_succ]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem ticks_le_one {code : Nat} (h : code ≤ oneCode) : ticks code ≤ 2^(1074 : Nat) := by
  rw [← ticks_one]
  exact ticks_strictMono.monotone h

theorem value_strictMono : StrictMono value := by
  intro left right h
  unfold value
  apply div_lt_div_of_pos_right
  · exact_mod_cast ticks_strictMono h
  · positivity

theorem value_nonnegative (code : Code) : 0 ≤ value code := by
  unfold value
  positivity

theorem value_le_one (code : Code) : value code ≤ 1 := by
  have h := ticks_le_one (code := code.val) (by have := code.isLt; omega)
  unfold value
  have hp : (0 : ℚ) < 2^(1074 : Nat) := by positivity
  apply (div_le_one hp).2
  exact_mod_cast h

end Stochastic.Numeric.IEEEUnit
