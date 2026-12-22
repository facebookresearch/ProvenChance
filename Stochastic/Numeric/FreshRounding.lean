-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Numeric.SRCell
public import Stochastic.Statistics.FiniteMomentTail
public meta import Mathlib.Tactic
@[expose] public section

namespace Stochastic.FreshRounding
open FloatLib.Floats.Formats.BinaryInterchange

/-- The next input and update may depend on the complete current state.
Each input carries the existing executable endpoint-validity check. -/
structure Plan (State : Type) where
  cell : State → SRCell.Cell FloatFormat.binary64
  update : State → Float → State

structure Result (State : Type) where
  state : State
  total : ℚ
  bias : ℚ

noncomputable def Result.centered {State : Type} (result : Result State) : ℝ :=
  ((result.total - result.bias : ℚ) : ℝ)

noncomputable def localCentered (cell : SRCell.Cell FloatFormat.binary64)
    (word : Fin BinaryGenerator.cardinal) : ℝ :=
  ((cell.value word - cell.input : ℚ) : ℝ) - (cell.drift : ℝ)

def prepend {State : Type} (cell : SRCell.Cell FloatFormat.binary64)
    (word : Fin BinaryGenerator.cardinal) (rest : Result State) : Result State :=
  { state := rest.state, total := cell.value word - cell.input + rest.total,
    bias := cell.drift + rest.bias }

theorem prepend_centered {State : Type} (cell : SRCell.Cell FloatFormat.binary64)
    (word : Fin BinaryGenerator.cardinal) (rest : Result State) :
    (prepend cell word rest).centered = localCentered cell word + rest.centered := by
  simp only [prepend, Result.centered, localCentered, Rat.cast_sub, Rat.cast_add]
  ring

/-- Each accepted operation draws an independent 32-bit ticket. This differs
from reusing a random-function value at a state-dependent query address. -/
def Plan.program {State : Type} (plan : Plan State) : Nat → State → Program (Result State)
  | 0, state => .pure ⟨state, 0, 0⟩
  | n + 1, state => BinaryMoments.wordProgram.bind (fun word =>
      (plan.program n (plan.update state ((plan.cell state).runtime word))).map
        (prepend (plan.cell state) word))

theorem local_mean (cell : SRCell.Cell FloatFormat.binary64) :
    BinaryMoments.wordProgram.expect (localCentered cell) = 0 := by
  unfold localCentered
  rw [Program.expect_sub, cell.mean_error, Program.expect_const]
  ring

theorem local_mse (cell : SRCell.Cell FloatFormat.binary64) :
    BinaryMoments.wordProgram.expect (fun word => localCentered cell word^2) ≤
      (cell.gap : ℝ)^2 := by
  let e : Fin BinaryGenerator.cardinal → ℝ := fun word =>
    ((cell.value word - cell.input : ℚ) : ℝ)
  have variance : BinaryMoments.wordProgram.expect (fun word => localCentered cell word^2) =
      BinaryMoments.wordProgram.expect (fun word => e word^2) - (cell.drift : ℝ)^2 := by
    have identity : (fun word => localCentered cell word^2) =
        (fun word => e word^2 - (2 * (cell.drift : ℝ)) * e word + (cell.drift : ℝ)^2) := by
      funext word
      dsimp [localCentered, e]
      ring
    rw [identity, Program.expect_add, Program.expect_sub, Program.expect_mul,
      Program.expect_const, show BinaryMoments.wordProgram.expect e = (cell.drift : ℝ) from cell.mean_error]
    ring
  have pointwise : ∀ word, e word^2 ≤ (cell.gap : ℝ)^2 := by
    intro word
    have converted : ((|cell.value word - cell.input| : ℚ) : ℝ) ≤ (cell.gap : ℝ) :=
      Rat.cast_le.mpr (cell.error_bound word)
    have bound : |e word| ≤ (cell.gap : ℝ) := by
      simpa only [e, Rat.cast_abs] using converted
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (e word)) bound 2
  rw [variance]
  have bound := BinaryMoments.wordProgram.expect_mono pointwise
  rw [Program.expect_const] at bound
  linarith [sq_nonneg (cell.drift : ℝ)]

/-- The sum centered by its actual, state-dependent finite-bit bias is
unbiased even when later rounding inputs depend on earlier Float results. -/
theorem Plan.centered_mean {State : Type} (plan : Plan State) (n : Nat) (initial : State) :
    (plan.program n initial).expect Result.centered = 0 := by
  induction n generalizing initial with
  | zero => simp [Plan.program, Result.centered]
  | succ n ih =>
    rw [Plan.program, Program.expect_bind]
    have internal (word : Fin BinaryGenerator.cardinal) :
        ((plan.program n (plan.update initial ((plan.cell initial).runtime word))).map
          (prepend (plan.cell initial) word)).expect Result.centered =
            localCentered (plan.cell initial) word := by
      rw [Program.expect_map]
      simp_rw [prepend_centered]
      rw [Program.expect_add, Program.expect_const, ih, add_zero]
    simp_rw [internal]
    exact local_mean _

/-- Fresh words suffice for a linear second-moment bound. Only the gap of
each checked cell is bounded; inputs need not be fixed or independent. -/
theorem Plan.centered_mse {State : Type} (plan : Plan State) (G : ℝ) (nonnegative : 0 ≤ G)
    (gap : ∀ state, ((plan.cell state).gap : ℝ) ≤ G) (n : Nat) (initial : State) :
    (plan.program n initial).expect (fun result => result.centered^2) ≤ (n : ℝ) * G^2 := by
  induction n generalizing initial with
  | zero => simp [Plan.program, Result.centered]
  | succ n ih =>
    rw [Plan.program, Program.expect_bind]
    have internal (word : Fin BinaryGenerator.cardinal) :
        ((plan.program n (plan.update initial ((plan.cell initial).runtime word))).map
          (prepend (plan.cell initial) word)).expect (fun result => result.centered^2) ≤
            localCentered (plan.cell initial) word^2 + (n : ℝ) * G^2 := by
      rw [Program.expect_map]
      have identity : (fun rest : Result State => (prepend (plan.cell initial) word rest).centered^2) =
          (fun rest : Result State => localCentered (plan.cell initial) word^2 +
            (2 * localCentered (plan.cell initial) word) * rest.centered + rest.centered^2) := by
        funext rest
        rw [prepend_centered]
        ring
      rw [identity, Program.expect_add, Program.expect_add, Program.expect_const,
        Program.expect_mul, plan.centered_mean, mul_zero, add_zero]
      exact add_le_add_right (ih _) _
    have bound := BinaryMoments.wordProgram.expect_mono internal
    rw [Program.expect_add, Program.expect_const] at bound
    have oneStep := local_mse (plan.cell initial)
    have gapNonnegative : 0 ≤ ((plan.cell initial).gap : ℝ) := by
      exact_mod_cast (abs_nonneg _ : 0 ≤ (plan.cell initial).gap)
    have squared : ((plan.cell initial).gap : ℝ)^2 ≤ G^2 := by
      nlinarith [gap initial, nonnegative]
    have result := bound.trans (add_le_add_left (oneStep.trans squared) ((n : ℝ) * G^2))
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using result

end Stochastic.FreshRounding
