-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module

public import Stochastic.ProgramLogic
public import Stochastic.Notation
public import Stochastic.ExactLaw

@[expose] public section

namespace Stochastic.Examples

open MeasureTheory Std.WP
open scoped ENNReal Stochastic.Program.Expectation

set_option experimental.vcgen true

/-- The second draw is executed only when the first coin is heads. This
worked example uses Lean's full do notation and the standard `vcgen` tactic. -/
def twoCoins : Program Bool := rand do
  let first ← sample[2]
  if first.val = 0 then
    let second ← sample[2]
    return decide (second.val = 0)
  else return false

theorem twoCoins_success :
    ⦃ (1/4 : ℝ≥0∞) ⦄ twoCoins ⦃ fun success => if success then 1 else 0 ⦄ := by
  vcgen [twoCoins]
  simp only [binderNameHint, ExactWPMonad.wp_ite, ExactWPMonad.wp_pure,
    Program.lintegral_uniform_two, Lean.Order.rel_eq_le]
  norm_num
  rw [Program.wp_uniform]
  simp only [Program.lintegral_uniform_two]
  norm_num
  rw [← ENNReal.mul_inv]
  norm_num
  all_goals simp

/-- The executable program's exact probability interpreter gives the same
probability; it is not an external unit-test claim. -/
theorem twoCoins_law : twoCoins.law true = (1/4 : ℝ≥0∞) := by
  have h := Program.exactProb_correct twoCoins id
  have he : twoCoins.exactProb id = (1/4 : ℚ≥0) := by
    change (Program.draw 2 (by decide) (fun first =>
      if first.val = 0 then Program.draw 2 (by decide) (fun second =>
        Program.pure (decide (second.val = 0))) else Program.pure false)).exactProb id = _
    norm_num [Program.exactProb, Fin.sum_univ_two]
  rw [he] at h
  have hs : {b : Bool | id b = true} = {true} := by ext b; simp
  rw [hs, PMF.toOuterMeasure_apply_singleton] at h
  rw [← h, ← ENNReal.coe_nnratCast, NNRat.cast_div, NNRat.cast_ofNat,
    ENNReal.coe_div (by norm_num)]
  norm_num

end Stochastic.Examples
