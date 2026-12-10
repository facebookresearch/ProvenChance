-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.IEEEUniform
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section
set_option exponentiation.threshold 2048

namespace Stochastic.Numeric.UnitFloatUp
open IEEEUnit

structure Input where
  rational : ℚ
  nonnegative : 0 ≤ rational
  atMostOne : rational ≤ 1

/-- A rational ticket is an exact integer floor, with no floating operation. -/
def ticket (q : Input) (h : q.rational < 1) : Fin (2^1074) :=
  ⟨Nat.floor (q.rational*(2^1074 : ℚ)), (Nat.floor_lt (mul_nonneg q.nonnegative (by positivity))).mpr (by
    exact (mul_lt_mul_of_pos_right h (by positivity)).trans_eq (by norm_num))⟩

def lowerCode (q : Input) (h : q.rational < 1) : Code := IEEEUniform.downCode (ticket q h)

theorem lowerCode_lt (q : Input) (h : q.rational < 1) : (lowerCode q h).val < oneCode :=
  (IEEEUniform.downPartition.native (ticket q h)).isLt

theorem lowerCode_cell (q : Input) (h : q.rational < 1) :
    value (lowerCode q h) ≤ q.rational ∧
      q.rational < (ticks ((lowerCode q h).val+1) : ℚ)/2^1074 := by
  have hc := IEEEUniform.downPartition.native_cell (ticket q h)
  change ticks (lowerCode q h).val ≤ Nat.floor (q.rational*(2^1074 : ℚ)) ∧
    Nat.floor (q.rational*(2^1074 : ℚ)) < ticks ((lowerCode q h).val+1) at hc
  have hlow := Nat.floor_le (mul_nonneg q.nonnegative (show (0 : ℚ) ≤ 2^1074 by positivity))
  have hhigh := Nat.lt_floor_add_one (q.rational*(2^1074 : ℚ))
  have hcl : (ticks (lowerCode q h).val : ℚ) ≤ Nat.floor (q.rational*(2^1074 : ℚ)) := by exact_mod_cast hc.1
  have hcu : (Nat.floor (q.rational*(2^1074 : ℚ)) : ℚ)+1 ≤ ticks ((lowerCode q h).val+1) := by exact_mod_cast hc.2
  constructor
  · unfold value
    exact (div_le_iff₀ (show (0 : ℚ) < 2^1074 by positivity)).mpr (hcl.trans hlow)
  · exact (lt_div_iff₀ (show (0 : ℚ) < 2^1074 by positivity)).mpr (hhigh.trans_le hcu)

/-- The least binary64 code greater than or equal to the supplied unit rational. -/
def code (q : Input) : Code :=
  if h : q.rational = 1 then ⟨oneCode,Nat.lt_succ_self _⟩
  else
    let hlt := lt_of_le_of_ne q.atMostOne h
    let lower := lowerCode q hlt
    if q.rational ≤ value lower then lower
    else ⟨lower.val+1,by have := lowerCode_lt q hlt; omega⟩

def native (q : Input) : Float := IEEEUnit.native (code q)

theorem value_one : value ⟨oneCode,Nat.lt_succ_self _⟩ = 1 := by
  unfold value
  rw [ticks_one]
  push_cast
  norm_num

theorem upward (q : Input) : q.rational ≤ value (code q) := by
  unfold code
  by_cases h : q.rational = 1
  · rw [dite_eq_left h,h,value_one]
  · rw [dite_eq_right h]
    dsimp only
    split_ifs with hlow
    · exact hlow
    · exact (lowerCode_cell q (lt_of_le_of_ne q.atMostOne h)).2.le

theorem finite (q : Input) : (native q).isFinite = true := IEEEUnit.finite _

theorem observed (q : Input) : IEEE.observed (native q) = value (code q) := IEEEUnit.observed _

theorem conservative (q : Input) : q.rational ≤ IEEE.observed (native q) ∧
    IEEE.observed (native q) ≤ 1 := by
  rw [observed]
  exact ⟨upward q,value_le_one _⟩

theorem real_conservative (q : Input) : (q.rational : ℝ) ≤ IEEE.real (native q) := by
  rw [native,IEEEUnit.real_value]
  exact_mod_cast upward q

end Stochastic.Numeric.UnitFloatUp
