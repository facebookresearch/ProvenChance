-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Statistics.FiniteMomentTail
public meta import Mathlib.Tactic
@[expose] public section

namespace Stochastic.BFloat16Quadratic
open scoped BigOperators

/-- The 65 consecutive bfloat16 numbers from 1 to 1.5, inclusive.
The state is the stored significand offset, not an unrounded real iterate. -/
abbrev State := Fin 65

def bits (state : State) : UInt16 := UInt16.ofNat (0x3f80 + state.val)

def value (state : State) : ℚ := (128 + (state.val : ℚ)) / 128

noncomputable def error (state : State) : ℝ := (value state : ℝ) - 5 / 4

/-- One fused SGD step for loss `(x-z)^2/2`, rate 1/2, and independent
uniform data `z` in {1, 1.5}. The other bit stochastically rounds the exact
dyadic update to bfloat16. Every intermediate integer is at most 129. -/
def step (state : State) (choice : Fin 4) : State :=
  let target := state.val + 64 * (choice.val % 2)
  let rounded := target / 2 + if target % 2 = 1 ∧ choice.val / 2 = 1 then 1 else 0
  ⟨rounded, by
    have hs := state.isLt
    have hc := choice.isLt
    have hm : choice.val % 2 < 2 := Nat.mod_lt _ (by decide)
    dsimp only [rounded, target]
    split_ifs <;> omega⟩

/-- Each operation consumes a fresh two-bit ticket; later states depend on
all earlier rounded results. The program therefore includes adaptation. -/
def program : Nat → State → Program State
  | 0, state => .pure state
  | n + 1, state => .draw 4 (by decide) (fun choice => program n (step state choice))

set_option maxHeartbeats 2000000 in
/-- Exact mean of the stored stochastic-rounding update. -/
theorem step_mean (state : State) :
    (Program.uniform 4 (by decide)).expect (fun choice => error (step state choice)) =
      error state / 2 := by
  fin_cases state <;>
    norm_num [Program.expect_uniform, Fin.sum_univ_succ, step, error, value]

set_option maxHeartbeats 2000000 in
/-- The data contribution is 1/64. The additional rounding variance is
exactly 1/65536 at the half-grid cells and zero at the representable cells. -/
theorem step_mse (state : State) :
    (Program.uniform 4 (by decide)).expect (fun choice => error (step state choice)^2) =
      error state^2 / 4 + 1 / 64 +
        if state.val % 2 = 1 then 1 / 65536 else 0 := by
  fin_cases state <;>
    norm_num [Program.expect_uniform, Fin.sum_univ_succ, step, error, value]

theorem step_mse_bound (state : State) :
    (Program.uniform 4 (by decide)).expect (fun choice => error (step state choice)^2) ≤
      error state^2 / 4 + 1025 / 65536 := by
  rw [step_mse]
  split_ifs <;> linarith

/-- A uniform-in-time bound on the actual bfloat16 state. The limiting
bound includes both stochastic data and stochastic-rounding error. -/
theorem mse_bound (n : Nat) (initial : State) :
    (program n initial).expect (fun state => error state^2) ≤
      (1 / 4 : ℝ)^n * error initial^2 +
        (1 - (1 / 4 : ℝ)^n) * (1025 / 49152) := by
  induction n generalizing initial with
  | zero => simp [program]
  | succ n ih =>
    have hp : 0 ≤ (1 / 4 : ℝ)^n := by positivity
    have inductionBound := (Program.uniform 4 (by decide)).expect_mono
      (fun choice => ih (step initial choice))
    have he : (program (n + 1) initial).expect (fun state => error state^2) =
        (Program.uniform 4 (by decide)).expect
          (fun choice => (program n (step initial choice)).expect (fun state => error state^2)) := rfl
    rw [he]
    calc
      _ ≤ (Program.uniform 4 (by decide)).expect (fun choice =>
          (1 / 4 : ℝ)^n * error (step initial choice)^2 +
            (1 - (1 / 4 : ℝ)^n) * (1025 / 49152)) := inductionBound
      _ = (1 / 4 : ℝ)^n * (Program.uniform 4 (by decide)).expect
          (fun choice => error (step initial choice)^2) +
            (1 - (1 / 4 : ℝ)^n) * (1025 / 49152) := by
        rw [Program.expect_add, Program.expect_mul, Program.expect_const]
      _ ≤ (1 / 4 : ℝ)^n * (error initial^2 / 4 + 1025 / 65536) +
          (1 - (1 / 4 : ℝ)^n) * (1025 / 49152) := by
        exact add_le_add_left (mul_le_mul_of_nonneg_left (step_mse_bound initial) hp) _
      _ = _ := by rw [pow_succ]; ring

/-- The expectation bound is an actual integral under the program's output
law, rather than an unrelated recurrence. -/
theorem integral_mse_bound (n : Nat) (initial : State) :
    (∫ state, error state^2 ∂(program n initial).law.toMeasure) ≤
      (1 / 4 : ℝ)^n * error initial^2 +
        (1 - (1 / 4 : ℝ)^n) * (1025 / 49152) := by
  rw [← Program.expect_eq_integral]
  exact mse_bound n initial

theorem error_probability (n : Nat) (initial : State) (t : ℝ) (positive : 0 < t) :
    (program n initial).law.toMeasure.real {state | t ≤ |error state|} ≤
      ((1 / 4 : ℝ)^n * error initial^2 +
        (1 - (1 / 4 : ℝ)^n) * (1025 / 49152)) / t^2 := by
  have tail := FiniteMomentTail.absolute_probability (program n initial) error
    (Measurable.of_discrete) 1 t positive
  norm_num only at tail
  exact tail.trans (div_le_div_of_nonneg_right (mse_bound n initial) (sq_nonneg t))

end Stochastic.BFloat16Quadratic
